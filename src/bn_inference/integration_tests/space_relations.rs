//! Space position relations (`space : subspace/proper_subspace/disjoint/intersects/equal : A : B :`):
//! exhaustive verification of the encoding on small Boolean models, parser and validation
//! errors, and integration with bindings, trap spaces, perturbations, and maximal trap space
//! enumeration.

use crate::bn_inference::constraints::{SpaceRelation, SpaceRelationKind};
use crate::bn_inference::integration_tests::{
    for_each_monotonicity_encoding, prepare_solver_for_enumeration, prepare_solver_for_exact,
    problem_from_aeon,
};
use crate::bn_inference::{
    BlockingAtom, DEFAULT_MAX_SPEC_EXPANSION_ARITY, InferenceProblem, MaximalTrapSpacesOptions,
    ProblemEncoder, SpaceValue, enumerate_maximal_trap_spaces,
};
use crate::smt_solver::extensions::monotonicity::MonotonicityEncoding;
use SpaceRelationKind::{Disjoint, Equal, Intersects, ProperSubspace, Subspace};
use SpaceValue::{Any, One, Zero};
use std::collections::{BTreeMap, BTreeSet};

/// The Boolean interval `[low, high]` of a concrete space value.
fn interval(value: SpaceValue) -> (bool, bool) {
    match value {
        Zero => (false, false),
        One => (true, true),
        Any => (false, true),
    }
}

/// The mathematical truth of `kind(left, right)` for two concrete Boolean spaces.
fn relation_holds(kind: SpaceRelationKind, left: &[SpaceValue], right: &[SpaceValue]) -> bool {
    assert_eq!(left.len(), right.len());
    match kind {
        Subspace => left.iter().zip(right).all(|(a, b)| {
            let (la, ha) = interval(*a);
            let (lb, hb) = interval(*b);
            (!lb || la) && (!ha || hb)
        }),
        Disjoint => left.iter().zip(right).any(|(a, b)| {
            let (la, ha) = interval(*a);
            let (lb, hb) = interval(*b);
            (la && !hb) || (lb && !ha)
        }),
        Intersects => left.iter().zip(right).all(|(a, b)| {
            let (la, ha) = interval(*a);
            let (lb, hb) = interval(*b);
            (!la || hb) && (!lb || ha)
        }),
        Equal => left == right,
        ProperSubspace => relation_holds(Subspace, left, right) && left != right,
    }
}

/// All concrete spaces over `n` Boolean variables.
fn all_spaces(n: usize) -> Vec<Vec<SpaceValue>> {
    let mut result = vec![Vec::new()];
    for _ in 0..n {
        let mut next = Vec::new();
        for prefix in result {
            for value in [Zero, One, Any] {
                let mut space = prefix.clone();
                space.push(value);
                next.push(space);
            }
        }
        result = next;
    }
    result
}

/// Decode the concrete values of `space`; an empty space is an error.
fn decode_space(
    encoder: &ProblemEncoder,
    space: &str,
    model: &z3::Model,
) -> Result<Vec<SpaceValue>, anyhow::Error> {
    encoder
        .decode_space(space, model)
        .into_values()
        .map(|value| value.ok_or_else(|| anyhow::anyhow!("space `{space}` is empty")))
        .collect()
}

/// For `n = 2` and `n = 3`, enumerate the `(A, B)` space pairs satisfying each relation and
/// compare them with the pairs that satisfy the mathematical relation. Since the projection
/// covers both spaces and all update functions are unconstrained (hence irrelevant), the
/// enumeration is exhaustive over all `9^n` pairs.
#[test]
fn formula_encoding_is_exhaustively_correct() -> Result<(), anyhow::Error> {
    for n in [2, 3] {
        let spaces = all_spaces(n);
        let expected_pairs = |kind| {
            spaces
                .iter()
                .flat_map(|a| {
                    let spaces = &spaces;
                    spaces.iter().map(move |b| (a.clone(), b.clone()))
                })
                .filter(|(a, b)| relation_holds(kind, a, b))
                .collect::<BTreeSet<_>>()
        };

        for kind in [Subspace, ProperSubspace, Disjoint, Intersects, Equal] {
            let expected = expected_pairs(kind);
            let mut problem = InferenceProblem::new();
            for index in 0..n {
                problem.declare_variable(&format!("x{index}"), (0, 1));
            }
            problem.declare_space("A")?;
            problem.declare_space("B")?;
            problem.assert_constraint(SpaceRelation::new(kind, "A", "B"))?;

            let projection = [
                BlockingAtom::Space("A".to_string()),
                BlockingAtom::Space("B".to_string()),
            ];
            let (encoder, mut solver) = prepare_solver_for_enumeration(
                problem,
                true,
                MonotonicityEncoding::InstantiatedEager,
                &projection,
            )?;
            let mut actual = BTreeSet::new();
            solver.check_enumerate(|_, model, _| {
                let a = decode_space(&encoder, "A", model)?;
                let b = decode_space(&encoder, "B", model)?;
                anyhow::ensure!(actual.insert((a, b)), "duplicate space pair for `{kind:?}`");
                Ok(())
            })?;
            assert_eq!(
                actual, expected,
                "relation `{kind:?}` on {n} variables does not match the mathematical relation"
            );
        }
    }
    Ok(())
}

/// All five relation annotations are read at the top level and under `perturbed`, where the
/// perturbation plays no role.
#[test]
fn relations_are_parsed_top_level_and_under_perturbation() -> Result<(), anyhow::Error> {
    let model = "a -?? a\n\
        #! space : declare : A\n\
        #! space : declare : B\n\
        #! space : declare : M\n\
        #! space : declare : target\n\
        #! perturbation : declare : p\n\
        #! space : subspace : A : B :\n\
        #! space : proper_subspace : A : B :\n\
        #! space : disjoint : A : B :\n\
        #! space : intersects : A : B :\n\
        #! space : equal : A : B :\n\
        #! perturbed : p : space : subspace : M : target :\n";
    let problem = problem_from_aeon(model)?;
    let relations = problem
        .constraints()
        .filter_map(|(constraint, perturbation)| {
            constraint.downcast_ref::<SpaceRelation>().map(|relation| {
                (
                    relation.kind().key().to_string(),
                    relation.left().to_string(),
                    relation.right().to_string(),
                    perturbation.clone(),
                )
            })
        })
        .collect::<BTreeSet<_>>();
    let expected = BTreeSet::from([
        (
            "disjoint".to_string(),
            "A".to_string(),
            "B".to_string(),
            None,
        ),
        ("equal".to_string(), "A".to_string(), "B".to_string(), None),
        (
            "intersects".to_string(),
            "A".to_string(),
            "B".to_string(),
            None,
        ),
        (
            "proper_subspace".to_string(),
            "A".to_string(),
            "B".to_string(),
            None,
        ),
        (
            "subspace".to_string(),
            "A".to_string(),
            "B".to_string(),
            None,
        ),
        (
            "subspace".to_string(),
            "M".to_string(),
            "target".to_string(),
            Some("p".to_string()),
        ),
    ]);
    assert_eq!(relations, expected);
    Ok(())
}

/// Several relations with the same kind and left space are read as separate constraints, both
/// at the top level and under `perturbed`.
#[test]
fn repeated_left_relations_are_parsed() -> Result<(), anyhow::Error> {
    let model = "a -?? a\n\
        #! space : declare : M\n\
        #! space : declare : avoid1\n\
        #! space : declare : avoid2\n\
        #! space : declare : t1\n\
        #! space : declare : t2\n\
        #! perturbation : declare : p\n\
        #! space : disjoint : M : avoid1 :\n\
        #! space : disjoint : M : avoid2 :\n\
        #! space : subspace : M : t1 :\n\
        #! space : subspace : M : t2 :\n\
        #! perturbed : p : space : disjoint : M : avoid1 :\n\
        #! perturbed : p : space : disjoint : M : avoid2 :\n\
        #! perturbed : p : space : subspace : M : t1 :\n\
        #! perturbed : p : space : subspace : M : t2 :\n";
    let problem = problem_from_aeon(model)?;
    let relations = problem
        .constraints()
        .filter_map(|(constraint, perturbation)| {
            constraint.downcast_ref::<SpaceRelation>().map(|relation| {
                (
                    relation.kind().key().to_string(),
                    relation.left().to_string(),
                    relation.right().to_string(),
                    perturbation.clone(),
                )
            })
        })
        .collect::<BTreeSet<_>>();
    let entries: [(&str, &str, &str, Option<&str>); 8] = [
        ("disjoint", "M", "avoid1", None),
        ("disjoint", "M", "avoid2", None),
        ("subspace", "M", "t1", None),
        ("subspace", "M", "t2", None),
        ("disjoint", "M", "avoid1", Some("p")),
        ("disjoint", "M", "avoid2", Some("p")),
        ("subspace", "M", "t1", Some("p")),
        ("subspace", "M", "t2", Some("p")),
    ];
    let expected = entries
        .into_iter()
        .map(|(kind, left, right, perturbation)| {
            (
                kind.to_string(),
                left.to_string(),
                right.to_string(),
                perturbation.map(str::to_string),
            )
        })
        .collect::<BTreeSet<_>>();
    assert_eq!(relations, expected);
    Ok(())
}

/// Repeated relations with different right spaces are enforced together: the second relation
/// can make the problem unsatisfiable on its own.
#[test]
fn repeated_left_relations_are_enforced_together() -> Result<(), anyhow::Error> {
    let mk_model = |avoid2_a: &str, t2_bindings: &str| {
        format!(
            "a -?? a\nb -?? b\n\
             #! space : declare : M\n\
             #! comparison : equal : `#M/a` : 1 :\n\
             #! comparison : equal : `#M/b` : 0 :\n\
             #! space : declare : avoid1\n\
             #! comparison : equal : `#avoid1/a` : 0 :\n\
             #! comparison : equal : `#avoid1/b` : 0 :\n\
             #! space : declare : avoid2\n\
             #! comparison : equal : `#avoid2/a` : {avoid2_a} :\n\
             #! comparison : equal : `#avoid2/b` : 0 :\n\
             #! space : declare : t1\n\
             #! comparison : equal : `#t1/a` : 1 :\n\
             #! space : declare : t2\n\
             {t2_bindings}\
             #! space : disjoint : M : avoid1 :\n\
             #! space : disjoint : M : avoid2 :\n\
             #! space : subspace : M : t1 :\n\
             #! space : subspace : M : t2 :\n"
        )
    };
    let unsat_models = [
        // `avoid2` becomes `10`, the same as `M`, so the second disjointness fails.
        ("second disjoint", mk_model("1", "")),
        // `t2` becomes `00`, which does not contain `M = 10`, so the second subspace fails.
        (
            "second subspace",
            mk_model(
                "0",
                "#! comparison : equal : `#t2/a` : 0 :\n\
                 #! comparison : equal : `#t2/b` : 0 :\n",
            ),
        ),
    ];

    for_each_monotonicity_encoding(|encoding| {
        let sat_model = mk_model("0", "");
        let (_, mut solver) =
            prepare_solver_for_exact(problem_from_aeon(&sat_model)?, true, encoding)?;
        anyhow::ensure!(
            solver.check()?.is_some(),
            "both repeated relations must hold together"
        );
        for (name, unsat_model) in &unsat_models {
            let (_, mut solver) =
                prepare_solver_for_exact(problem_from_aeon(unsat_model)?, true, encoding)?;
            anyhow::ensure!(
                solver.check()?.is_none(),
                "the `{name}` conflict must be unsatisfiable"
            );
        }
        Ok(())
    })
}

/// Malformed position relations, metadata on them (always hard), and unknown keys under
/// `space` are rejected with a clear message.
#[test]
fn malformed_relations_are_rejected() {
    let cases = [
        (
            "#! space : declare : A\n#! space : subspace : A :",
            "is incomplete",
        ),
        (
            "#! space : declare : A\n#! space : declare : B\n#! space : subspace : A : B",
            "is incomplete",
        ),
        (
            "#! space : declare : A\n#! space : declare : B\n#! space : disjoint : A : B : weight : 1",
            "always hard",
        ),
        (
            "#! space : declare : A\n#! space : declare : B\n#! space : proper_subspace : A : B : weight : 1",
            "always hard",
        ),
        (
            "#! space : declare : A\n#! space : declare : B\n#! space : intersects : A : B : priority_class : 2",
            "always hard",
        ),
        (
            "#! space : declare : A\n#! space : declare : B\n#! space : declare : C\n\
             #! space : disjoint : A : B :\n#! space : disjoint : A : C : weight : 1",
            "always hard",
        ),
        (
            "#! space : declare : A\n#! space : declare : B\n#! space : declare : C\n\
             #! space : disjoint : A : B :\n#! space : disjoint : A : C : priority_class : 2",
            "always hard",
        ),
        (
            "#! space : declare : A\n#! space : declare : B\n#! space : declare : C\n\
             #! space : disjoint : A : B : C :",
            "Unexpected `C`",
        ),
        (
            "#! space : declare : A\n#! space : declare : B\n#! space : declare : C\n\
             #! space : equal : A : B : extra : 1",
            "Unexpected `extra`",
        ),
        (
            "#! space : declare : A\n#! space : subpsace : A : B :",
            "Unexpected `subpsace` in `space`",
        ),
        (
            "#! space : declare : A\n#! perturbation : declare : p\n#! perturbed : p : space : intersects : A : B : weight : 1",
            "always hard",
        ),
        (
            "#! space : declare : A\n#! space : declare : B\n#! space : declare : C\n\
             #! perturbation : declare : p\n\
             #! perturbed : p : space : subspace : A : B :\n\
             #! perturbed : p : space : subspace : A : C : priority_class : 2",
            "always hard",
        ),
        (
            "#! space : declare : A\n#! perturbation : declare : p\n#! perturbed : p : space : equal :",
            "is incomplete",
        ),
    ];
    for (annotations, expected) in cases {
        let model = format!("a -?? a\n{annotations}\n");
        let message = problem_from_aeon(&model)
            .err()
            .unwrap_or_else(|| panic!("`{annotations}` must be rejected"))
            .to_string();
        assert!(message.contains(expected), "`{annotations}`: {message}");
    }
}

/// A relation that references an undeclared space is rejected, naming the annotation and the
/// unknown space.
#[test]
fn unknown_spaces_are_rejected() {
    for key in [
        "subspace",
        "proper_subspace",
        "disjoint",
        "intersects",
        "equal",
    ] {
        let model = format!("a -?? a\n#! space : declare : A\n#! space : {key} : A : missing :\n");
        let message = problem_from_aeon(&model)
            .err()
            .unwrap_or_else(|| panic!("unknown space in `{key}` must be rejected"))
            .to_string();
        assert!(
            message.contains(&format!("space : {key} : A : missing")),
            "`{key}`: {message}"
        );
        assert!(
            message.contains("Space `missing` not found."),
            "`{key}`: {message}"
        );
    }

    let model = "a -?? a\n#! space : subspace : missing : A :\n";
    let message = problem_from_aeon(model)
        .err()
        .expect("unknown left space must be rejected")
        .to_string();
    assert!(message.contains("Space `missing` not found."), "{message}");
}

/// Spaces (and hence space relations) are Boolean-only.
#[test]
fn non_boolean_models_are_rejected() -> Result<(), anyhow::Error> {
    let mut problem = InferenceProblem::new();
    problem.declare_variable("x", (0, 2));
    problem.declare_space("A")?;
    problem.declare_space("B")?;
    problem.assert_constraint(SpaceRelation::subspace("A", "B"))?;
    let Err(error) = ProblemEncoder::prepare(
        problem,
        true,
        MonotonicityEncoding::InstantiatedEager,
        true,
        DEFAULT_MAX_SPEC_EXPANSION_ARITY,
    ) else {
        panic!("a non-Boolean model with spaces must be rejected");
    };
    assert!(error.to_string().contains("Boolean"), "{error}");
    Ok(())
}

/// A satisfiable model combining all five relations with bindings, `trap_space`, and a
/// `perturbed` relation, plus unsatisfiable variants for each individual composition.
#[test]
fn relations_compose_with_bindings_trap_spaces_and_solver() -> Result<(), anyhow::Error> {
    let sat_model = "a -?? a\nb -?? b\n$a: a\n$b: b\n\
        #! space : declare : target\n\
        #! comparison : equal : `#target/a` : 1 :\n\
        #! comparison : equal : `#target/b` : `*` :\n\
        #! space : declare : avoid\n\
        #! comparison : equal : `#avoid/a` : 0 :\n\
        #! comparison : equal : `#avoid/b` : 0 :\n\
        #! space : declare : overlap\n\
        #! comparison : equal : `#overlap/a` : 1 :\n\
        #! space : declare : M\n\
        #! comparison : equal : `#M/a` : 1 :\n\
        #! comparison : equal : `#M/b` : 0 :\n\
        #! space : subspace : M : target :\n\
        #! space : proper_subspace : M : target :\n\
        #! space : disjoint : M : avoid :\n\
        #! space : intersects : M : overlap :\n\
        #! space : equal : overlap : M :\n\
        #! space : trap_space : M :\n\
        #! perturbation : declare : p\n\
        #! perturbed : p : space : intersects : M : target :\n";

    // A trap-space conflict: `f_a = 0` leaves `a = 1` in `M`.
    let trap_conflict = sat_model.replace("$a: a", "$a: 0");

    let unsat_models = [
        // `f_a = 0`, so `M` with `a = 1` cannot be a trap space.
        ("trap_space", trap_conflict.as_str()),
        // `M` is `a = 0` but `target` is `a = 1`.
        (
            "subspace",
            "a -?? a\n\
             #! space : declare : M\n#! comparison : equal : `#M/a` : 0 :\n\
             #! space : declare : target\n#! comparison : equal : `#target/a` : 1 :\n\
             #! space : subspace : M : target :\n",
        ),
        // `M = 10` and `avoid = 1*` intersect at `10`.
        (
            "disjoint",
            "a -?? a\nb -?? b\n\
             #! space : declare : M\n\
             #! comparison : equal : `#M/a` : 1 :\n\
             #! comparison : equal : `#M/b` : 0 :\n\
             #! space : declare : avoid\n\
             #! comparison : equal : `#avoid/a` : 1 :\n\
             #! comparison : equal : `#avoid/b` : `*` :\n\
             #! space : disjoint : M : avoid :\n",
        ),
        // `M = 10` and `avoid = 00` do not intersect.
        (
            "intersects",
            "a -?? a\nb -?? b\n\
             #! space : declare : M\n\
             #! comparison : equal : `#M/a` : 1 :\n\
             #! comparison : equal : `#M/b` : 0 :\n\
             #! space : declare : avoid\n\
             #! comparison : equal : `#avoid/a` : 0 :\n\
             #! comparison : equal : `#avoid/b` : 0 :\n\
             #! space : intersects : M : avoid :\n",
        ),
        // `M = 10` and `target = 1*` are not equal.
        (
            "equal",
            "a -?? a\nb -?? b\n\
             #! space : declare : M\n\
             #! comparison : equal : `#M/a` : 1 :\n\
             #! comparison : equal : `#M/b` : 0 :\n\
             #! space : declare : target\n\
             #! comparison : equal : `#target/a` : 1 :\n\
             #! comparison : equal : `#target/b` : `*` :\n\
             #! space : equal : M : target :\n",
        ),
        // `M = 10` and `target = 10` are equal, so `M` is not a proper subspace of `target`.
        (
            "proper_subspace",
            "a -?? a\nb -?? b\n\
             #! space : declare : M\n\
             #! comparison : equal : `#M/a` : 1 :\n\
             #! comparison : equal : `#M/b` : 0 :\n\
             #! space : declare : target\n\
             #! comparison : equal : `#target/a` : 1 :\n\
             #! comparison : equal : `#target/b` : 0 :\n\
             #! space : proper_subspace : M : target :\n",
        ),
    ];

    for_each_monotonicity_encoding(|encoding| {
        let problem = problem_from_aeon(sat_model)?;
        let (encoder, mut solver) = prepare_solver_for_exact(problem, true, encoding)?;
        let model = solver
            .check()?
            .expect("the combined position-constraint model must be satisfiable");
        let space = |name: &str| decode_space(&encoder, name, &model).unwrap();
        let (target, avoid, overlap, m) = (
            space("target"),
            space("avoid"),
            space("overlap"),
            space("M"),
        );
        assert_eq!(target, vec![One, Any]);
        assert_eq!(avoid, vec![Zero, Zero]);
        assert_eq!(m, vec![One, Zero]);
        assert_eq!(overlap, vec![One, Zero]);
        assert!(relation_holds(Subspace, &m, &target));
        assert!(relation_holds(ProperSubspace, &m, &target));
        assert!(relation_holds(Disjoint, &m, &avoid));
        assert!(relation_holds(Intersects, &m, &overlap));
        assert!(relation_holds(Equal, &overlap, &m));

        for (name, unsat_model) in &unsat_models {
            let problem = problem_from_aeon(unsat_model)?;
            let (_, mut solver) = prepare_solver_for_exact(problem, true, encoding)?;
            assert!(
                solver.check()?.is_none(),
                "the `{name}` conflict must be unsatisfiable"
            );
        }
        Ok(())
    })
}

/// Position constraints are ordinary hard problem constraints, so maximal trap space
/// enumeration respects them (including an UNSAT position constraint yielding no spaces).
#[test]
fn relations_work_with_maximal_trap_space_enumeration() -> Result<(), anyhow::Error> {
    let sat_model = "a -?? a\nb -?? b\n$a: 1\n$b: b\n\
        #! space : declare : M\n\
        #! comparison : equal : `#M/a` : 1 :\n\
        #! comparison : equal : `#M/b` : `*` :\n\
        #! space : declare : avoid\n\
        #! comparison : in : `#avoid/b` : `{0, 1}` :\n\
        #! space : disjoint : M : avoid :\n";
    let unsat_model = "a -?? a\nb -?? b\n$a: 1\n$b: b\n\
        #! space : declare : M\n\
        #! comparison : equal : `#M/a` : 1 :\n\
        #! comparison : equal : `#M/b` : 0 :\n\
        #! space : declare : avoid\n\
        #! comparison : equal : `#avoid/a` : 1 :\n\
        #! comparison : equal : `#avoid/b` : 0 :\n\
        #! space : disjoint : M : avoid :\n";

    for encoding in super::MONOTONICITY_ENCODINGS {
        let problem = problem_from_aeon(sat_model)?;
        let variables = Vec::from_iter(problem.variables());
        let result = enumerate_maximal_trap_spaces(
            problem,
            "M",
            &MaximalTrapSpacesOptions {
                encoding,
                ..Default::default()
            },
        )?;
        // With `f_a = 1` and `f_b = b`, the only maximal trap space satisfying the bindings
        // (`a = 1, b = *`) and the disjointness constraint is `a = 1, b = *`.
        assert_eq!(
            result,
            vec![BTreeMap::from([(variables[0], One), (variables[1], Any)])],
            "encoding `{encoding:?}`"
        );

        let problem = problem_from_aeon(unsat_model)?;
        let result = enumerate_maximal_trap_spaces(
            problem,
            "M",
            &MaximalTrapSpacesOptions {
                encoding,
                ..Default::default()
            },
        )?;
        assert!(
            result.is_empty(),
            "encoding `{encoding:?}`: the position constraint is unsatisfiable"
        );
    }
    Ok(())
}
