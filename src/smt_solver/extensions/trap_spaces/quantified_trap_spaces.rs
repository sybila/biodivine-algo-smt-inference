use super::TrapSpaceExtension;
use crate::smt_solver::extensions::silence_quantified_optimization_warning;
use crate::smt_solver::{FunctionDataRegistry, SolverExtension};
use log::info;
use std::rc::Rc;
use z3::ast::Bool;

/// Enforces the subspace specifications of a [`FunctionDataRegistry`] with quantified formulas
/// ([`crate::smt_solver::FnSpec::mk_quantified`]), asserted in the first pre-check.
///
/// Meant for quantified monotonicity: monotonicity then holds everywhere, so the `up` / `down`
/// variants of each specification, which the decoding relies on, follow from it.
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
            for specification in function.specifications() {
                let spec = specification.original();

                // If the output interval is trivial (whole domain), the specification is always true,
                // so it does not need to be quantified.
                if !spec.has_trivial_output_interval() {
                    formulas.push(spec.mk_quantified(function.symbol()));
                }
            }
        }
        info!(
            "Trap spaces: {} quantified specification(s) asserted.",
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
}
