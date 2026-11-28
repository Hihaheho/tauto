//! Generate bytecode stacks and compare them with the result of splitting the
//! evaluation context at the nearest matching handler.
use tauto_vm::code::{ArmT, Code, HandleT, Op, Pat, PrimOp, Q};
use tauto_vm::{Captured, Program, Value};

const CONCAT: Op = Op::Prim { prim: 0, argc: 2 };

fn literal(program: &mut Program, text: &str) -> Op {
    let index = program.consts.len() as u32;
    program.consts.push(Value::text(text));
    Op::Const(index)
}

fn code(program: &mut Program, name: String, slots: u32, ops: Vec<Op>) -> u32 {
    let index = program.codes.len() as u32;
    program.codes.push(Code {
        ops,
        slots,
        params: Vec::new(),
        name: name.into(),
    });
    index
}

fn load(slot: u32) -> Op {
    Op::Load {
        slot,
        deref: false,
        take: false,
        indirect: false,
    }
}

fn handler_stack(depth: usize, matching: usize, calls: usize, events: usize) -> Program {
    let mut p = tauto_vm::compile(&tauto_nir::Package::default()).unwrap();
    p.names.push("request".into());
    p.prims.push(PrimOp::Concat);
    let quant = [Q::Zero, Q::Once, Q::Many][calls];
    let mut inner = Vec::new();
    for event in 0..events {
        inner.push(literal(&mut p, &format!("e{event}")));
        inner.push(Op::Perform {
            op: 0,
            quant,
            argc: 1,
        });
        if event > 0 {
            inner.push(CONCAT);
        }
    }
    for level in (0..depth).rev() {
        let mut body = vec![literal(&mut p, &format!("b{level}("))];
        body.append(&mut inner);
        body.extend([CONCAT, Op::Unhandle, literal(&mut p, ")"), CONCAT, Op::Ret]);
        let body_code = code(&mut p, format!("body{level}"), 0, body);

        let mut arm = vec![literal(&mut p, &format!("a{level}["))];
        if calls == 0 {
            arm.extend([load(0), CONCAT]);
        }
        for i in 0..calls {
            arm.extend([
                load(1),
                load(0),
                literal(&mut p, &i.to_string()),
                CONCAT,
                Op::Call {
                    argc: 1,
                    ticked: false,
                },
                CONCAT,
            ]);
        }
        arm.extend([literal(&mut p, "]"), CONCAT, Op::Ret]);
        let arm_code = code(&mut p, format!("arm{level}"), 2, arm);
        let handle = p.handles.len() as u32;
        p.handles.push(HandleT {
            body: body_code,
            aliases: Vec::new(),
            arms: vec![ArmT {
                op: if matching & (1 << level) != 0 {
                    "request"
                } else {
                    "other"
                }
                .into(),
                pats: vec![Pat::Bind {
                    slot: 0,
                    borrow: false,
                }],
                k: (calls > 0).then_some(1),
                code: arm_code,
                aliases: Vec::new(),
            }],
        });
        inner.push(Op::Handle(handle));
    }
    let mut root = vec![literal(&mut p, "root:")];
    root.append(&mut inner);
    root.extend([CONCAT, Op::Ret]);
    let function = code(&mut p, "root".into(), 0, root);
    p.fns.push(function);
    p
}

fn wrap_bodies(levels: std::ops::Range<usize>, value: String) -> String {
    levels
        .rev()
        .fold(value, |body, level| format!("b{level}({body})"))
}

// Fold the operations as a deep handler. Returning from the final resumption
// runs the remaining bodies. Aborting instead returns directly to the caller.
fn handle_events(
    selected: usize,
    depth: usize,
    calls: usize,
    events: usize,
    event: usize,
    answers: String,
) -> String {
    if event == events {
        return wrap_bodies(selected..depth, answers);
    }
    let arg = format!("e{event}");
    let payload = if calls == 0 {
        arg
    } else {
        (0..calls)
            .map(|i| {
                handle_events(
                    selected,
                    depth,
                    calls,
                    events,
                    event + 1,
                    format!("{answers}{arg}{i}"),
                )
            })
            .collect()
    };
    format!("a{selected}[{payload}]")
}

#[test]
fn nearest_handler_splits_and_restores_the_operand_stack() {
    tauto_parse::install();
    for depth in 1..=4 {
        for matching in 1..(1 << depth) {
            let selected = (0..depth).rfind(|i| matching & (1 << i) != 0).unwrap();
            for calls in 0..=2 {
                for events in 1..=2 {
                    let arm = handle_events(selected, depth, calls, events, 0, String::new());
                    let expected = format!("root:{}", wrap_bodies(0..selected, arm));
                    let program = handler_stack(depth, matching, calls, events);
                    let value = tauto_vm::call(&program, &mut Captured::default(), 0, vec![], 1000)
                        .expect("handler program returns");
                    assert_eq!(
                        value.as_text().unwrap().as_ref(),
                        expected,
                        "depth {depth}, matching {matching:b}, calls {calls}, events {events}"
                    );
                }
            }
        }
    }
}
