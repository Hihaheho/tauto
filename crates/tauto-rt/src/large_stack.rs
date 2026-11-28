//! The stack a `rust.main-thread` program runs on (`crate::set_run_on_main_thread`).
//!
//! The main thread keeps running the program, since host APIs such as macOS's
//! AppKit only work there, but it first switches to a stack of
//! [`crate::stack_bytes`], the size every other thread of the program gets.
//! A recursion that ends with a thread of its own then ends on the main
//! thread too.
//!
//! When the program still runs past the end of that stack, the process
//! reports it on the standard error and exits with 1. The fault is caught in
//! the guard pages below the stack; any other fault goes to the handler that
//! was there before.

#[cfg(not(target_family = "wasm"))]
const MESSAGE: &[u8] = b"tauto: the program ran out of stack on the main thread \
(rust.main-thread); give it more with rust.stack-mb in Tauto.eure or TAUTO_STACK_MB\n";

/// Runs `f` on a stack of `bytes` on the calling thread.
#[cfg(not(target_family = "wasm"))]
pub(crate) fn run<R>(bytes: usize, f: impl FnOnce() -> R) -> R {
    stacker::grow(bytes, move || {
        // The new stack's top is near this frame.
        let marker = 0u8;
        let top = std::ptr::addr_of!(marker) as usize;
        tauto_rt_signal::watch_stack(top.saturating_sub(bytes), top, MESSAGE);
        let result = f();
        tauto_rt_signal::unwatch_stack();
        result
    })
}

#[cfg(target_family = "wasm")]
pub(crate) fn run<R>(_bytes: usize, f: impl FnOnce() -> R) -> R {
    f()
}
