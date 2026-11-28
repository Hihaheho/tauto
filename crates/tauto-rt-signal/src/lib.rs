//! The only unsafe code of the run-time library, kept apart so `tauto-rt`
//! stays `#![forbid(unsafe_code)]`: installing a handler for the requests to
//! end the process (SIGINT, SIGTERM) and ending the process from inside one,
//! and reporting a fault in a stack the runtime switched to (`watch_stack`).
//! Without Unix signals both do nothing.

/// A signal handler: it runs inside the signal, so it may only touch atomics
/// and call `exit_now`.
pub type Handler = extern "C" fn(i32);

/// Installs `handler` for SIGINT and SIGTERM. Whether it was installed.
pub fn install(handler: Handler) -> bool {
    #[cfg(unix)]
    {
        let h = handler as libc::sighandler_t;
        // SAFETY: `signal` with a valid function pointer; what the handler
        // may do is its caller's contract (`Handler`).
        unsafe {
            libc::signal(libc::SIGINT, h) != libc::SIG_ERR
                && libc::signal(libc::SIGTERM, h) != libc::SIG_ERR
        }
    }
    #[cfg(not(unix))]
    {
        let _ = handler;
        false
    }
}

/// Ends the process at once with `code`, running nothing more; safe inside a
/// signal handler.
pub fn exit_now(code: i32) -> ! {
    #[cfg(unix)]
    // SAFETY: `_exit` is async-signal-safe and takes any status.
    unsafe {
        libc::_exit(code)
    }
    #[cfg(not(unix))]
    std::process::exit(code)
}

/// Until [`unwatch_stack`], a fault (SIGSEGV, SIGBUS) at an address from a
/// little below `low` to `high` is reported: `message` is written to the
/// standard error and the process exits with 1. `low..high` is a stack the
/// runtime switched to, so such a fault is the program running past its end.
/// Any other fault goes to the handler that was there before. Without Unix
/// signals it does nothing.
pub fn watch_stack(low: usize, high: usize, message: &'static [u8]) {
    #[cfg(unix)]
    overflow::watch(low, high, message);
    #[cfg(not(unix))]
    let _ = (low, high, message);
}

/// Ends what [`watch_stack`] started.
pub fn unwatch_stack() {
    #[cfg(unix)]
    overflow::unwatch();
}

#[cfg(unix)]
mod overflow {
    use std::sync::atomic::{AtomicUsize, Ordering};

    /// The lowest and highest address of the guarded range: the stack and the
    /// pages below it. `0, 0` when no program runs on it.
    static LOW: AtomicUsize = AtomicUsize::new(0);
    static HIGH: AtomicUsize = AtomicUsize::new(0);
    /// How far below the stack a fault still counts as its overflow: a frame
    /// can step over the one guard page.
    const BELOW: usize = 1 << 20;

    static mut PREVIOUS_SEGV: Option<libc::sigaction> = None;
    static mut PREVIOUS_BUS: Option<libc::sigaction> = None;

    static MESSAGE: AtomicUsize = AtomicUsize::new(0);
    static MESSAGE_LEN: AtomicUsize = AtomicUsize::new(0);

    pub(super) fn watch(low: usize, high: usize, message: &'static [u8]) {
        MESSAGE.store(message.as_ptr() as usize, Ordering::SeqCst);
        MESSAGE_LEN.store(message.len(), Ordering::SeqCst);
        LOW.store(low.saturating_sub(BELOW), Ordering::SeqCst);
        HIGH.store(high.saturating_add(BELOW), Ordering::SeqCst);
        // SAFETY: the handler only reads atomics, writes to fd 2 and exits,
        // or hands the signal back to the previous handler. The previous
        // handlers are read once, before ours replaces them.
        unsafe {
            if (*std::ptr::addr_of!(PREVIOUS_SEGV)).is_none() {
                PREVIOUS_SEGV = install(libc::SIGSEGV);
                PREVIOUS_BUS = install(libc::SIGBUS);
            }
        }
    }

    pub(super) fn unwatch() {
        LOW.store(0, Ordering::SeqCst);
        HIGH.store(0, Ordering::SeqCst);
    }

    unsafe fn install(signal: libc::c_int) -> Option<libc::sigaction> {
        unsafe {
            let mut action: libc::sigaction = std::mem::zeroed();
            action.sa_sigaction = handler as *const () as usize;
            action.sa_flags = libc::SA_SIGINFO | libc::SA_ONSTACK;
            libc::sigemptyset(&mut action.sa_mask);
            let mut previous: libc::sigaction = std::mem::zeroed();
            (libc::sigaction(signal, &action, &mut previous) == 0).then_some(previous)
        }
    }

    extern "C" fn handler(
        signal: libc::c_int,
        info: *mut libc::siginfo_t,
        context: *mut libc::c_void,
    ) {
        // SAFETY: the kernel hands a valid `siginfo_t` to an `SA_SIGINFO` handler.
        let addr = unsafe { fault_addr(info) };
        let (low, high) = (LOW.load(Ordering::SeqCst), HIGH.load(Ordering::SeqCst));
        if low < high && (low..high).contains(&addr) {
            // SAFETY: `write` and `_exit` are async-signal-safe; the message
            // is a `'static` slice.
            unsafe {
                let (ptr, len) = (
                    MESSAGE.load(Ordering::SeqCst),
                    MESSAGE_LEN.load(Ordering::SeqCst),
                );
                libc::write(2, ptr as *const libc::c_void, len);
                libc::_exit(1);
            }
        }
        // SAFETY: the previous handler was read before ours was installed,
        // and nothing writes it after.
        unsafe {
            let previous = if signal == libc::SIGSEGV {
                *std::ptr::addr_of!(PREVIOUS_SEGV)
            } else {
                *std::ptr::addr_of!(PREVIOUS_BUS)
            };
            match previous {
                Some(p) if p.sa_sigaction != libc::SIG_DFL && p.sa_sigaction != libc::SIG_IGN => {
                    if p.sa_flags & libc::SA_SIGINFO != 0 {
                        let f: extern "C" fn(libc::c_int, *mut libc::siginfo_t, *mut libc::c_void) =
                            std::mem::transmute(p.sa_sigaction);
                        f(signal, info, context);
                    } else {
                        let f: extern "C" fn(libc::c_int) = std::mem::transmute(p.sa_sigaction);
                        f(signal);
                    }
                }
                _ => {
                    // The default action: put it back, and the fault comes again on return.
                    let mut action: libc::sigaction = std::mem::zeroed();
                    action.sa_sigaction = libc::SIG_DFL;
                    libc::sigaction(signal, &action, std::ptr::null_mut());
                }
            }
        }
    }

    #[cfg(any(target_os = "linux", target_os = "android"))]
    unsafe fn fault_addr(info: *mut libc::siginfo_t) -> usize {
        unsafe { (*info).si_addr() as usize }
    }

    #[cfg(not(any(target_os = "linux", target_os = "android")))]
    unsafe fn fault_addr(info: *mut libc::siginfo_t) -> usize {
        unsafe { (*info).si_addr as usize }
    }
}
