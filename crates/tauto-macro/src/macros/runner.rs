//! What runs a macro's function. Expansion does not know the executor: it is
//! given one (`Options::runner`), which calls a checked function with the
//! host's answers (`macro_warn`, `elab_*`, global names, `syn_expand`) and
//! its limits on steps and values.

use std::rc::Rc;

use tauto_nibcheck::types::TypeReport;
use tauto_surface::macros::Node;
use tauto_surface::surface::{Name, Program};

/// Answers `elab_*`; none outside a typed macro.
pub type ElabFn = Rc<dyn Fn(&str, &[Node]) -> Result<Node, String>>;

/// Answers what a global name of the macro's program means.
pub type ResolveGlobalFn = Rc<dyn Fn(&str) -> Result<tauto_surface::identity::DeclRef, String>>;

/// The host a macro runs under: its limits, and what it answers.
pub struct Host {
    pub max_steps: u64,
    pub max_allocations: u64,
    /// Work done by the latest VM attempt, including a suspended or failed one.
    pub attempt: CallStats,
    /// The `macro_warn`s of the calls: message, byte, code.
    pub warnings: Vec<(String, u64, String)>,
    pub elab: Option<ElabFn>,
    pub resolve_global: Option<ResolveGlobalFn>,
    /// The `syn_expand` answers so far: what was asked, and its expansion.
    pub expanded: Vec<(Node, Node)>,
}

impl Host {
    pub fn new(max_steps: u64, max_allocations: u64) -> Self {
        Host {
            max_steps,
            max_allocations,
            attempt: CallStats::default(),
            warnings: Vec::new(),
            elab: None,
            resolve_global: None,
            expanded: Vec::new(),
        }
    }

    pub(crate) fn run_limited(
        &mut self,
        limits: &super::expand::Limits,
        file_steps: &mut u64,
        run: impl FnOnce(&mut Self) -> Result<(Node, CallStats), CallError>,
    ) -> Result<(Node, CallStats), CallError> {
        let file_left = limits.file_steps - *file_steps;
        let call_left = self.max_steps;
        if file_left == 0 {
            return Err(CallError::FileBudget);
        }
        if call_left == 0 {
            return Err(CallError::Interrupted);
        }
        let allowance = call_left.min(file_left);
        self.max_steps = allowance;
        self.attempt = CallStats::default();
        let result = run(self);
        let used = match &result {
            Ok((_, stats)) => *stats,
            Err(_) => self.attempt,
        };
        *file_steps += used.steps.min(allowance);
        self.max_steps = call_left - used.steps.min(allowance);
        if used.steps > allowance || matches!(result, Err(CallError::Interrupted)) {
            return Err(if file_left < call_left {
                CallError::FileBudget
            } else {
                CallError::Interrupted
            });
        }
        if used.allocations > self.max_allocations {
            return Err(CallError::Memory);
        }
        self.max_allocations -= used.allocations;
        let (out, mut stats) = result?;
        if out.size() > limits.output_nodes {
            return Err(CallError::OutputNodes);
        }
        stats.steps = limits.call_steps - self.max_steps;
        stats.allocations = limits.allocations - self.max_allocations;
        Ok((out, stats))
    }
}

#[derive(Debug, Clone, Copy, Default, PartialEq, Eq)]
pub struct CallStats {
    pub steps: u64,
    pub allocations: u64,
}

/// Why a call made no value.
#[derive(Debug, Clone)]
pub enum CallError {
    /// The macro performed `macro_error`: the message, the byte it is about,
    /// and the code.
    MacroError(String, u64, String),
    /// The step limit ran out.
    Interrupted,
    FileBudget,
    OutputNodes,
    /// The macro made more values than the host allows.
    Memory,
    /// The macro used an operation a macro may not.
    NotAllowed(String),
    /// The macro asked `syn_expand` for an expression the host has not
    /// expanded yet: the host expands it and runs the macro again.
    NeedExpand(Node),
    /// Any other failure, as it is shown.
    Other(String),
}

impl std::fmt::Display for CallError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            CallError::MacroError(m, _, _) | CallError::Other(m) => write!(f, "{m}"),
            CallError::NotAllowed(n) => write!(f, "{n}"),
            CallError::Interrupted => write!(f, "the step limit ran out"),
            CallError::FileBudget => write!(f, "the file step limit ran out"),
            CallError::OutputNodes => write!(f, "the output node limit was exceeded"),
            CallError::Memory => write!(f, "too many values"),
            CallError::NeedExpand(_) => write!(f, "an expansion was asked"),
        }
    }
}

/// Calls the function `name` of a checked program with `args`. `report` is
/// the program's report with the prelude's.
pub trait MacroRunner: std::fmt::Debug + Send + Sync {
    fn call(
        &self,
        program: &Program,
        report: &TypeReport,
        name: &Name,
        args: &[Node],
        host: &mut Host,
    ) -> Result<(Node, CallStats), CallError>;
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::macros::expand::Limits;

    #[test]
    fn nested_expansion_replay_and_later_calls_share_file_steps() {
        let limits = Limits {
            call_steps: 10,
            file_steps: 8,
            ..Limits::default()
        };
        let mut file_steps = 0;
        let mut outer = Host::new(limits.call_steps, limits.allocations);
        let paused = outer.run_limited(&limits, &mut file_steps, |host| {
            assert_eq!(host.max_steps, 8);
            host.attempt = CallStats {
                steps: 3,
                allocations: 2,
            };
            Err(CallError::NeedExpand(Node::text("inner")))
        });
        assert!(matches!(paused, Err(CallError::NeedExpand(_))));
        let mut inner = Host::new(limits.call_steps, limits.allocations);
        inner
            .run_limited(&limits, &mut file_steps, |host| {
                assert_eq!(host.max_steps, 5);
                Ok((
                    Node::text("inner"),
                    CallStats {
                        steps: 2,
                        allocations: 0,
                    },
                ))
            })
            .unwrap();
        let (_, stats) = outer
            .run_limited(&limits, &mut file_steps, |host| {
                assert_eq!(host.max_steps, 3);
                assert_eq!(host.max_allocations, limits.allocations - 2);
                Ok((
                    Node::text("outer"),
                    CallStats {
                        steps: 3,
                        allocations: 0,
                    },
                ))
            })
            .unwrap();
        assert_eq!(stats.steps, 6);
        assert_eq!(stats.allocations, 2);
        assert_eq!(file_steps, 8);
        let denied = inner.run_limited(&limits, &mut file_steps, |_| panic!("exhausted"));
        assert!(matches!(denied, Err(CallError::FileBudget)));
    }

    #[test]
    fn rejected_output_still_spends_steps() {
        let limits = Limits {
            output_nodes: 0,
            ..Limits::default()
        };
        let mut file_steps = 0;
        let mut host = Host::new(limits.call_steps, limits.allocations);
        let result = host.run_limited(&limits, &mut file_steps, |_| {
            Ok((
                Node::text("result"),
                CallStats {
                    steps: 4,
                    allocations: 1,
                },
            ))
        });
        assert!(matches!(result, Err(CallError::OutputNodes)));
        assert_eq!(file_steps, 4);
    }
}
