//! Run this file under Miri as well as the ordinary native test runner.
//! It exercises the same arena source embedded in generated Wasm modules.
#![allow(dead_code, clippy::mut_from_ref)]
mod arena {
    use serde_json::Value;
    fn dispatch(_: u32, _: &Value) -> Value {
        unreachable!()
    }
    fn access_value(_: u32, _: u32, _: &Value) -> Value {
        unreachable!()
    }
    mod abi {
        include!("../src/javascript/wasm_runtime.rs");

        #[test]
        fn mutable_view_keeps_its_owner_alive() {
            let owner = store(vec![10_i64, 20], "vector");
            let child = Frame::with(|frame| {
                let value = frame.write::<Vec<i64>>(&owner);
                frame.view_mut(&mut value[0], 0, false)
            });
            release(owner["handle"].as_u64().unwrap() as u32);
            Frame::with(|frame| *frame.write::<i64>(&child) += 2);
            Frame::with(|frame| assert_eq!(*frame.read::<i64>(&child), 12));
            release(child["handle"].as_u64().unwrap() as u32);
            assert!(HANDLES.with(|h| h.borrow().is_empty()));
        }
        #[test]
        fn a_handle_past_u32_is_refused_not_cut_to_another() {
            let owner = store(vec![10_i64], "vector");
            let id = owner["handle"].as_u64().unwrap();
            let wide = json!({ "handle": id + (1_u64 << 32) });
            let refused = std::panic::catch_unwind(|| handle_id(&wide));
            assert!(refused.is_err());
            release(id as u32);
        }
        #[test]
        fn nested_loans_unlock_in_reverse_order() {
            let owner = store(vec![1_i64, 2], "vector");
            let slice = Frame::with(|frame| {
                let data = frame.write::<Vec<i64>>(&owner);
                frame.view_mut(data.as_mut_slice(), 0, false)
            });
            let element = Frame::with(|frame| {
                let data = frame.slice_mut::<i64>(&slice);
                frame.view_mut(&mut data[1], 0, false)
            });
            release(slice["handle"].as_u64().unwrap() as u32);
            Frame::with(|frame| *frame.write::<i64>(&element) = 42);
            release(element["handle"].as_u64().unwrap() as u32);
            let v = Frame::with(|frame| take::<Vec<i64>>(&owner, &frame));
            assert_eq!(v, vec![1, 42]);
        }
        #[test]
        fn multiple_shared_views_do_not_invalidate_each_other() {
            let owner = store(String::from("hello"), "text");
            let (first, second) = Frame::with(|frame| {
                let a = frame.read::<String>(&owner);
                let first = frame.view(a, 0, false);
                let b = frame.read::<String>(&owner);
                (first, frame.view(b, 0, false))
            });
            release(first["handle"].as_u64().unwrap() as u32);
            Frame::with(|frame| assert_eq!(frame.read::<String>(&second), "hello"));
            release(second["handle"].as_u64().unwrap() as u32);
            let s = Frame::with(|frame| take::<String>(&owner, &frame));
            assert_eq!(s, "hello");
        }
        #[test]
        fn callback_scope_retires_transitive_stack_views() {
            let mut stack_value = 7_i64;
            let r = &mut stack_value;
            let child = Frame::with_scoped(anchor(&r), |scoped, _| {
                let view = scoped.view_mut(r, 0, false);
                Frame::with(|frame| {
                    let x = frame.write::<i64>(&view);
                    frame.view_mut(x, 0, false)
                })
            });
            assert!(HANDLES.with(|h| {
                !h.borrow()
                    .contains_key(&(child["handle"].as_u64().unwrap() as u32))
            }));
            stack_value = 9;
            assert_eq!(stack_value, 9);
        }
        #[test]
        fn erased_iterator_lifetime_is_backed_by_its_parent_loan() {
            struct Cursor<'a>(std::slice::Iter<'a, i64>);
            let owner = store(vec![10_i64, 20], "vector");
            let id = Frame::with(|frame| {
                let cursor = Cursor(frame.read::<Vec<i64>>(&owner).iter());
                let cursor: Cursor<'static> = unsafe { std::mem::transmute(cursor) };
                insert(Box::new(cursor), frame.loans(), true)
            });
            let cursor = json!({"handle":id});
            release(owner["handle"].as_u64().unwrap() as u32);
            let item = Frame::with(|frame| {
                let value = frame.write::<Cursor<'static>>(&cursor).0.next().unwrap();
                frame.view(value, 0, false)
            });
            release(id);
            Frame::with(|frame| assert_eq!(*frame.read::<i64>(&item), 10));
            release(item["handle"].as_u64().unwrap() as u32);
            assert!(HANDLES.with(|h| h.borrow().is_empty()));
        }
    }
}
