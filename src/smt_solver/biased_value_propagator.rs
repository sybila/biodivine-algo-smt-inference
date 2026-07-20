//! Implements "biased" user propagator that tells the solver to prefer specific values
//! for listed variables.

use std::collections::BTreeMap;
use std::ffi::{c_uint, c_void};
use z3_sys::{Z3_ast, Z3_context, Z3_solver, Z3_solver_callback};

// TODO:
//   Some notes for the final implementation:
//     - First, we must make sure this code correctly implements reference counting
//       (it is possible it already does).
//     - Second, we should also provide an implementation for the optimize solver.
//     - Third, we should make an API for this that is entirely safe (again, relies on correct
//       usage of reference counting).
//     - Fourth, this currently only works with Bools; we need to add support for integers as well.
//     - Fifth, I'm not sure if this also works for larger ASTs or just variables; we need to make
//       sure we only register single variables if that is what is supported (but right now,
//       that's the only thing the encoder supports).

// Define the user context that we will pass back and forth to Z3.
// It holds our Z3 context and the bias map for the variables.
struct BiasPropagator {
    ctx: Z3_context,
    // Maps the variable ASTs to the target phase we want to bias
    bias_map: BTreeMap<Z3_ast, bool>,
}

// We must provide minimal stubs for the base propagator callbacks.
unsafe extern "C" fn push_cb(_user_context: *mut c_void, _callback: Z3_solver_callback) {}

unsafe extern "C" fn pop_cb(
    _user_context: *mut c_void,
    _callback: Z3_solver_callback,
    _num_scopes: c_uint,
) {
}

unsafe extern "C" fn fresh_cb(user_context: *mut c_void, _ctx: Z3_context) -> *mut c_void {
    // When Z3 forks a sub-solver, we can reuse the same user context.
    user_context
}

// 3. Define the actual decide callback where the magic happens.
unsafe extern "C" fn decide_cb(
    user_context: *mut c_void,
    cb: Z3_solver_callback,
    app: Z3_ast,
    bit: c_uint,
    phase: bool, // Z3's default chosen phase for this split
) {
    // Reconstruct our state from the void pointer
    let state = unsafe { &*(user_context as *mut BiasPropagator) };

    // Look up if we registered a bias for this specific variable
    if let Some(&desired_phase) = state.bias_map.get(&app) {
        // If Z3's current plan is different from our bias, override it!
        if phase != desired_phase {
            // Tell Z3 to queue our desired phase instead
            unsafe {
                z3_sys::Z3_solver_next_split(state.ctx, cb, app, bit, i32::from(desired_phase));
            }
        }
    }
}

pub(crate) unsafe fn register_value_propagator(
    ctx: Z3_context,
    solver: Z3_solver,
    biases: &[(Z3_ast, bool)],
) {
    let propagator = Box::new(BiasPropagator {
        ctx,
        bias_map: BTreeMap::from_iter(biases.iter().cloned()),
    });

    unsafe {
        // Convert the context into a raw pointer so we can hand it to Z3
        // without Rust dropping it prematurely.
        let user_context = Box::into_raw(propagator) as *mut c_void;

        // Initialize User Propagator
        z3_sys::Z3_solver_propagate_init(
            ctx,
            solver,
            user_context,
            Some(push_cb),
            Some(pop_cb),
            Some(fresh_cb),
        );

        let val_false = z3_sys::Z3_mk_false(ctx).unwrap();
        let val_true = z3_sys::Z3_mk_true(ctx).unwrap();

        for (var, val) in biases {
            // Tell Z3 to *initially* set the value to the expected one.
            z3_sys::Z3_solver_set_initial_value(
                ctx,
                solver,
                *var,
                if *val { val_true } else { val_false },
            );

            // Tell Z3 to let us know if the variable will be branched upon.
            z3_sys::Z3_solver_propagate_register(ctx, solver, *var);
        }

        // Register the `decide` callback itself
        z3_sys::Z3_solver_propagate_decide(ctx, solver, Some(decide_cb));
    }
}
