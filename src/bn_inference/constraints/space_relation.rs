use crate::bn_inference::constraints::{
    ConstraintStrings, check_space_exists, sorted_map, space_bounds,
};
use crate::bn_inference::impl_simple_as_inference_constraint;
use crate::bn_inference::{Encoder, InferenceProblem, SimpleInferenceConstraint};
use anyhow::{Error, anyhow, bail};
use biodivine_lib_param_bn::ModelAnnotation;
use z3::ast::Bool;

/// The relation between the two spaces of a [`SpaceRelation`].
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum SpaceRelationKind {
    /// `A ⊆ B`: every state of `A` is also in `B`.
    Subspace,
    /// `A ⊊ B`: every state of `A` is in `B`, and `A` and `B` are not identical (a strict
    /// subspace).
    ProperSubspace,
    /// `A ∩ B = ∅`: the spaces have no state in common.
    Disjoint,
    /// `A ∩ B ≠ ∅`: the spaces have at least one state in common (the dual of [`Self::Disjoint`]).
    Intersects,
    /// `A = B`: the spaces are identical.
    Equal,
}

impl SpaceRelationKind {
    /// The annotation key of this relation.
    pub fn key(self) -> &'static str {
        match self {
            SpaceRelationKind::Subspace => ConstraintStrings::SUBSPACE,
            SpaceRelationKind::ProperSubspace => ConstraintStrings::PROPER_SUBSPACE,
            SpaceRelationKind::Disjoint => ConstraintStrings::DISJOINT,
            SpaceRelationKind::Intersects => ConstraintStrings::INTERSECTS,
            SpaceRelationKind::Equal => ConstraintStrings::EQUAL,
        }
    }

    /// Read the relation kind from an annotation key, or `None` if the key is not a space relation.
    pub fn from_key(key: &str) -> Option<Self> {
        match key {
            ConstraintStrings::SUBSPACE => Some(SpaceRelationKind::Subspace),
            ConstraintStrings::PROPER_SUBSPACE => Some(SpaceRelationKind::ProperSubspace),
            ConstraintStrings::DISJOINT => Some(SpaceRelationKind::Disjoint),
            ConstraintStrings::INTERSECTS => Some(SpaceRelationKind::Intersects),
            ConstraintStrings::EQUAL => Some(SpaceRelationKind::Equal),
            _ => None,
        }
    }

    /// Whether `key` is one of the space relation annotation keys.
    pub fn is_key(key: &str) -> bool {
        Self::from_key(key).is_some()
    }

    /// Encode this relation over the per-variable `(low, high)` bound atoms of the left and
    /// right space. The two slices must follow the same variable order.
    pub(crate) fn mk_formula(self, left: &[(Bool, Bool)], right: &[(Bool, Bool)]) -> Bool {
        assert_eq!(
            left.len(),
            right.len(),
            "Correctness violation: Space bound vectors of different lengths."
        );

        let mut terms = Vec::new();
        let mut differences = Vec::new();
        for ((low_left, high_left), (low_right, high_right)) in left.iter().zip(right) {
            match self {
                SpaceRelationKind::Subspace => {
                    terms.push(low_right.implies(low_left));
                    terms.push(high_left.implies(high_right));
                }
                SpaceRelationKind::ProperSubspace => {
                    terms.push(low_right.implies(low_left));
                    terms.push(high_left.implies(high_right));
                    differences.push(low_left.xor(low_right));
                    differences.push(high_left.xor(high_right));
                }
                SpaceRelationKind::Disjoint => {
                    // The intervals are disjoint iff one lies strictly before the other.
                    let left_before_right = Bool::and(&[low_left.clone(), high_right.not()]);
                    let right_before_left = Bool::and(&[low_right.clone(), high_left.not()]);
                    terms.push(Bool::or(&[left_before_right, right_before_left]));
                }
                SpaceRelationKind::Intersects => {
                    // The intervals intersect iff `low_left <= high_right` and
                    // `low_right <= high_left`.
                    terms.push(Bool::or(&[low_left.not(), high_right.clone()]));
                    terms.push(Bool::or(&[low_right.not(), high_left.clone()]));
                }
                SpaceRelationKind::Equal => {
                    terms.push(low_left.iff(low_right));
                    terms.push(high_left.iff(high_right));
                }
            }
        }

        match self {
            SpaceRelationKind::Disjoint => Bool::or(&terms),
            // `A ⊊ B` is `A ⊆ B` and at least one bound differs.
            SpaceRelationKind::ProperSubspace => {
                Bool::and(&[Bool::and(&terms), Bool::or(&differences)])
            }
            _ => Bool::and(&terms),
        }
    }
}

/// A hard, Boolean-only position relation between two declared spaces:
///
/// - `space : subspace : A : B :` requires `A ⊆ B`;
/// - `space : proper_subspace : A : B :` requires `A ⊊ B` (a subspace that is not equal to `B`);
/// - `space : disjoint : A : B :` requires `A ∩ B = ∅`;
/// - `space : intersects : A : B :` requires `A ∩ B ≠ ∅`;
/// - `space : equal : A : B :` requires `A = B`.
///
/// For Boolean spaces, each variable `v` of a space has an interval `[low[v], high[v]]`, so the
/// relations are expressed purely with the space bound atoms:
///
/// - `A ⊆ B` iff for every `v`, `low_B[v] ⇒ low_A[v]` and `high_A[v] ⇒ high_B[v]`;
/// - `A ⊊ B` iff `A ⊆ B` and for some `v`, `low_A[v] ≠ low_B[v]` or `high_A[v] ≠ high_B[v]`;
/// - `A ∩ B = ∅` iff for some `v`, `(low_A[v] ∧ ¬high_B[v]) ∨ (low_B[v] ∧ ¬high_A[v])`
///   (the negation of the condition that every pair of intervals intersects);
/// - `A ∩ B ≠ ∅` is the negation of the previous formula;
/// - `A = B` iff both bounds are equal for every `v`.
///
/// The formulas contain no function symbols, so they hold regardless of the update functions and
/// work with every solver encoding. These constraints are always hard: `weight` and
/// `priority_class` metadata are rejected. They read no update function, so under `perturbed`
/// they apply to the unperturbed network and the perturbation plays no role (with a warning, like
/// other constraints without update functions).
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct SpaceRelation {
    kind: SpaceRelationKind,
    left: String,
    right: String,
}

impl SpaceRelation {
    /// Create the relation `kind` between the declared spaces `left` and `right`.
    pub fn new(kind: SpaceRelationKind, left: &str, right: &str) -> Self {
        SpaceRelation {
            kind,
            left: left.to_string(),
            right: right.to_string(),
        }
    }

    /// `left ⊆ right`.
    pub fn subspace(left: &str, right: &str) -> Self {
        Self::new(SpaceRelationKind::Subspace, left, right)
    }

    /// `left ⊊ right` (a subspace that is not equal to `right`).
    pub fn proper_subspace(left: &str, right: &str) -> Self {
        Self::new(SpaceRelationKind::ProperSubspace, left, right)
    }

    /// `left ∩ right = ∅`.
    pub fn disjoint(left: &str, right: &str) -> Self {
        Self::new(SpaceRelationKind::Disjoint, left, right)
    }

    /// `left ∩ right ≠ ∅`.
    pub fn intersects(left: &str, right: &str) -> Self {
        Self::new(SpaceRelationKind::Intersects, left, right)
    }

    /// `left = right`.
    pub fn equal(left: &str, right: &str) -> Self {
        Self::new(SpaceRelationKind::Equal, left, right)
    }

    pub fn kind(&self) -> SpaceRelationKind {
        self.kind
    }

    pub fn left(&self) -> &str {
        &self.left
    }

    pub fn right(&self) -> &str {
        &self.right
    }

    /// The annotation of this relation, e.g. `space : subspace : A : B`.
    pub fn annotation(&self) -> String {
        format!(
            "space : {} : {} : {}",
            self.kind.key(),
            self.left,
            self.right
        )
    }

    /// A human-readable description of the relation.
    pub fn describe(&self) -> String {
        match self.kind {
            SpaceRelationKind::Subspace => {
                format!("space `{}` is a subspace of `{}`", self.left, self.right)
            }
            SpaceRelationKind::ProperSubspace => {
                format!(
                    "space `{}` is a proper subspace of `{}`",
                    self.left, self.right
                )
            }
            SpaceRelationKind::Disjoint => {
                format!("space `{}` is disjoint from `{}`", self.left, self.right)
            }
            SpaceRelationKind::Intersects => {
                format!("space `{}` intersects `{}`", self.left, self.right)
            }
            SpaceRelationKind::Equal => {
                format!("space `{}` equals `{}`", self.left, self.right)
            }
        }
    }

    /// Read all space relations from `annotation` (the root, or a `perturbed : <name>` node).
    ///
    /// The syntax is
    /// `space : <subspace|proper_subspace|disjoint|intersects|equal> : <A> : <B> :`. A relation is
    /// always hard, so metadata (`weight` / `priority_class`) is rejected. Malformed relations
    /// report the offending part; unknown spaces fail later, in validation.
    pub fn read_from(annotation: &ModelAnnotation) -> Result<Vec<Self>, Error> {
        let Some(root) = annotation.get_child(&[ConstraintStrings::SPACE]) else {
            return Ok(Vec::new());
        };

        let mut result = Vec::new();
        for (key, node) in sorted_map(root.children()) {
            let Some(kind) = SpaceRelationKind::from_key(key) else {
                continue;
            };
            let expected = format!("space : {key} : <A> : <B> :");
            read_relation_kind(kind, key, node, &expected, &mut result)?;
        }
        Ok(result)
    }
}

/// Parse the subtree of one relation key (`space : <key> : ...`) into `result`.
fn read_relation_kind(
    kind: SpaceRelationKind,
    key: &str,
    node: &ModelAnnotation,
    expected: &str,
    result: &mut Vec<SpaceRelation>,
) -> Result<(), Error> {
    if let Some(value) = node.value() {
        let value = value.trim();
        let line = if value.is_empty() {
            format!("space : {key}")
        } else {
            format!("space : {key} : {value}")
        };
        bail!("`{line}` is incomplete; expected `{expected}`");
    }
    if node.children().is_empty() {
        bail!("`space : {key}` is incomplete; expected `{expected}`");
    }

    for (left, left_node) in sorted_map(node.children()) {
        if left.trim().is_empty() {
            bail!("`space : {key}` has an empty space name; expected `{expected}`");
        }
        let line = format!("space : {key} : {left}");

        // A line that stops after the first space leaves the next space as the value of `left`.
        if let Some(value) = left_node.value() {
            let value = value.trim();
            if !value.is_empty() {
                bail!("`{line} : {value}` is incomplete; expected `{expected}`");
            }
        }

        let rights = sorted_map(left_node.children());
        if rights.is_empty() {
            bail!("`{line}` is incomplete; expected `{expected}`");
        }

        for (right, right_node) in rights {
            if right.trim().is_empty() {
                bail!("`{line}` has an empty second space name; expected `{expected}`");
            }
            let line = format!("{line} : {right}");
            if let Some(value) = right_node.value()
                && !value.trim().is_empty()
            {
                bail!(
                    "Unexpected value `{}` in `{line}`; expected `{expected}`",
                    value.trim()
                );
            }
            if let Some(next) = sorted_map(right_node.children()).into_keys().next() {
                if next == ConstraintStrings::WEIGHT || next == ConstraintStrings::PRIORITY_CLASS {
                    bail!("`{line}` is always hard (no `weight` or `priority_class`).");
                }
                bail!("Unexpected `{next}` in `{line}`; expected `{expected}`");
            }
            result.push(SpaceRelation::new(kind, left, right));
        }
    }
    Ok(())
}

impl SimpleInferenceConstraint for SpaceRelation {
    /// Checks that both referenced spaces exist.
    fn validate(&self, problem: &InferenceProblem) -> Result<(), Error> {
        for space in [&self.left, &self.right] {
            check_space_exists(problem, space)
                .map_err(|err| anyhow!("In `{}`: {err}", self.annotation()))?;
        }
        Ok(())
    }

    /// Encode the relation over the `low` / `high` bound atoms of both spaces.
    fn mk_assertion(&self, encoder: &dyn Encoder) -> Result<Bool, Error> {
        let variables = encoder.problem().variables().collect::<Vec<_>>();
        let left = variables
            .iter()
            .map(|variable| space_bounds(encoder, &self.left, *variable))
            .collect::<Vec<_>>();
        let right = variables
            .iter()
            .map(|variable| space_bounds(encoder, &self.right, *variable))
            .collect::<Vec<_>>();
        Ok(self.kind.mk_formula(&left, &right))
    }
}

impl_simple_as_inference_constraint!(SpaceRelation);
