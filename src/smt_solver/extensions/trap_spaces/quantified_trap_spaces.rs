use super::TrapSpaceExtension;
use crate::smt_solver::extensions::silence_quantified_optimization_warning;
use crate::smt_solver::utils::MapDynAst;
use crate::smt_solver::{FunctionDataRegistry, SolverExtension};
use log::info;
use std::rc::Rc;
use z3::ast::Bool;

/// Enforces the subspace specifications of a [`FunctionDataRegistry`], asserted in the first
/// pre-check.
///
/// Meant for quantified monotonicity: monotonicity then holds everywhere, so the `up` / `down`
/// variants of each specification, which the decoding relies on, follow from it. This also lets
/// a specification whose arguments are all monotone use the minimum/maximum extreme points
/// ([`crate::smt_solver::FnSpec::mk_expanded_monotone_with`]) instead of quantifying over every
/// input. Other specifications keep the quantified form
/// ([`crate::smt_solver::FnSpec::mk_quantified`]).
pub struct QuantifiedTrapSpaces {
    function_data: Rc<FunctionDataRegistry>,
    /// Whether the formulas were already generated (in the first pre-check).
    generated: bool,
}

impl QuantifiedTrapSpaces {
    pub fn new(function_data: Rc<FunctionDataRegistry>) -> Self {
        // Silence the z3 warning "WARNING: optimization with quantified constraints is not supported"
        silence_quantified_optimization_warning();
        QuantifiedTrapSpaces {
            function_data,
            generated: false,
        }
    }
}

impl TrapSpaceExtension for QuantifiedTrapSpaces {}

impl SolverExtension for QuantifiedTrapSpaces {
    fn pre_check(&mut self) -> anyhow::Result<Vec<Bool>> {
        if self.generated {
            return Ok(vec![]);
        }
        self.generated = true;

        let mut formulas = Vec::new();
        for function in self.function_data.functions() {
            let monotone_arguments = function.monotone_arguments();
            let all_arguments_monotone = !monotone_arguments.is_empty()
                && monotone_arguments.len() == function.symbol().arity();
            for specification in function.specifications() {
                let spec = specification.original();

                // If the output interval is trivial (whole domain), the specification is always true,
                // so it does not need to be enforced.
                if spec.has_trivial_output_interval() {
                    continue;
                }
                let formula = if all_arguments_monotone {
                    // Monotonicity holds everywhere, so the whole box is checked at its minimum
                    // and maximum extreme point instead of quantifying over every input.
                    spec.mk_expanded_monotone_with(
                        |arguments| {
                            function
                                .symbol()
                                .apply(&arguments.iter().dyn_vec())
                                .as_bool()
                                .expect("Correctness violation: Specifications are Boolean only.")
                                .clone()
                        },
                        monotone_arguments,
                    )
                } else {
                    spec.mk_quantified(function.symbol())
                };
                formulas.push(formula);
            }
        }
        info!(
            "Trap spaces: {} specification formula(s) asserted.",
            formulas.len()
        );
        Ok(formulas)
    }
}

#[cfg(test)]
mod tests {
    use super::QuantifiedTrapSpaces;
    use crate::smt_solver::{
        FnSpec, FunctionData, FunctionDataRegistry, SoftConstraintStrategy, Solver,
    };
    use std::rc::Rc;
    use z3::ast::Bool;
    use z3::{FuncDecl, Sort};

    #[test]
    /// Test that a simple specification is enforced by the trap-space extension.
    fn specification_is_enforced() -> anyhow::Result<()> {
        // `f(x)` has the specification "`f(0) = 1`", so `f(0) = 0` is impossible.
        let (tt, ff) = (Bool::from_bool(true), Bool::from_bool(false));
        // `FuncDecl` cannot be cloned, but the same declaration can be built twice.
        let mk_f = || FuncDecl::new("f", &[&Sort::bool()], &Sort::bool());
        let mut data = FunctionData::new(mk_f(), vec![(0, 1)], (0, 1))?;
        data.add_specification(FnSpec::new(
            vec![(ff.clone(), ff.clone())],
            (tt.clone(), tt),
        ))?;
        let mut functions = FunctionDataRegistry::default();
        functions.declare(data)?;

        let extension = QuantifiedTrapSpaces::new(Rc::new(functions));
        let mut solver = Solver::new(SoftConstraintStrategy::FORBIDDEN, vec![Box::new(extension)])?;

        let f_0 = mk_f().apply(&[&ff]).as_bool().unwrap();
        solver.assert(&f_0.not())?;
        assert!(solver.check()?.is_none());
        Ok(())
    }

    #[test]
    /// An all-monotone specification is checked at its two extreme points, not quantified.
    fn monotone_specification_uses_extreme_points() -> anyhow::Result<()> {
        let (tt, ff) = (Bool::from_bool(true), Bool::from_bool(false));
        let mk_f = || FuncDecl::new("f", &[&Sort::bool()], &Sort::bool());
        let mut data = FunctionData::new(mk_f(), vec![(0, 1)], (0, 1))?;
        data.set_monotonicity(0, crate::smt_solver::Monotonicity::Positive)?;
        data.add_specification(FnSpec::new(
            vec![(ff.clone(), tt.clone())],
            (tt.clone(), tt),
        ))?;
        let mut functions = FunctionDataRegistry::default();
        functions.declare(data)?;

        let mut extension = QuantifiedTrapSpaces::new(Rc::new(functions));
        let formulas = crate::smt_solver::SolverExtension::pre_check(&mut extension)?;
        assert_eq!(formulas.len(), 1);
        assert!(
            !formulas[0].to_string().contains("forall"),
            "expected extreme-point formula, got {}",
            formulas[0]
        );
        Ok(())
    }
}
