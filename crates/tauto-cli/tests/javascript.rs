//! Execute generated modules and compare with the reference evaluator.
use std::{
    fs,
    process::Command,
    sync::atomic::{AtomicU64, Ordering},
};
static NEXT: AtomicU64 = AtomicU64::new(0);
fn directory() -> std::path::PathBuf {
    let p = std::env::temp_dir().join(format!(
        "tauto-javascript-{}-{}",
        std::process::id(),
        NEXT.fetch_add(1, Ordering::Relaxed)
    ));
    fs::create_dir_all(&p).unwrap();
    p
}
#[test]
fn cli_build_run_and_errors() {
    let dir = directory();
    let input = dir.join("input.taut");
    let output = dir.join("out");
    fs::write(&input, &r#"show(&42)"#.to_string()).unwrap();
    for command in ["build", "run"] {
        let out = Command::new(env!("CARGO_BIN_EXE_tauto"))
            .args([command, "--backend", "javascript", "-o"])
            .arg(&output)
            .arg(&input)
            .output()
            .unwrap();
        assert!(
            out.status.success(),
            "{}",
            String::from_utf8_lossy(&out.stderr)
        );
        if command == "run" {
            assert_eq!(String::from_utf8(out.stdout).unwrap(), "42\n");
        }
    }
    fs::write(
        &input,
        &r#"show(&(9223372036854775807 + 1))"#.to_string(),
    )
    .unwrap();
    let out = Command::new(env!("CARGO_BIN_EXE_tauto"))
        .args(["run", "--backend", "javascript", "-o"])
        .arg(&output)
        .arg(&input)
        .output()
        .unwrap();
    assert!(!out.status.success());
    assert!(String::from_utf8_lossy(&out.stderr).contains("the number is too large"));
    let out = Command::new(env!("CARGO_BIN_EXE_tauto"))
        .args(["build", "--backend", "typo"])
        .arg(&input)
        .output()
        .unwrap();
    assert_eq!(out.status.code(), Some(2));
    fs::remove_dir_all(dir).unwrap();
}

fn run_host(source: &str, host: &str) -> std::process::Output {
    let pkg = tauto::nir::compile(source).unwrap();
    let dir = directory();
    fs::write(
        dir.join("program.mjs"),
        tauto_jsgen::generate(&pkg).unwrap(),
    )
    .unwrap();
    fs::write(
        dir.join("main.mjs"),
        format!("import {{run}} from './program.mjs';\n{host}"),
    )
    .unwrap();
    let out = Command::new("node")
        .arg(dir.join("main.mjs"))
        .output()
        .unwrap();
    fs::remove_dir_all(dir).unwrap();
    out
}

#[test]
fn async_extern_resumes_inside_handler() {
    let out = run_host(
        r#"extern { fn delayed(n: i64): i64 ! {wait} }
effect ask(): i64 resume 1
let x := handle { delayed(40) + perform ask() } with { ask(), k => k(2) }
show(&x)"#,
        "await run(console.log, { delayed: n => new Promise(resolve => setTimeout(() => resolve(n), 5)) });",
    );
    assert!(
        out.status.success(),
        "{}",
        String::from_utf8_lossy(&out.stderr)
    );
    assert_eq!(String::from_utf8(out.stdout).unwrap(), "42\n");
}

#[test]
fn async_extern_in_multi_shot_continuation() {
    let out = run_host(
        r#"extern { fn delayed(n: i64): i64 ! {wait} }
effect choose(): Bool resume ω
let x := handle { delayed(if perform choose() { 10 } else { 20 }) } with {
  choose(), k => k(true) + k(false)
}
show(&x)"#,
        "let calls=0; await run(console.log, { delayed: async n => { calls++; await Promise.resolve(); return n; } }); if(calls!==2)throw new Error('expected two calls');",
    );
    assert!(
        out.status.success(),
        "{}",
        String::from_utf8_lossy(&out.stderr)
    );
    assert_eq!(String::from_utf8(out.stdout).unwrap(), "30\n");
}

#[test]
fn async_extern_rejection_propagates() {
    let out = run_host(
        r#"extern { fn delayed(n: i64): i64 ! {wait} }
show(&delayed(1))"#,
        "const error = new Error('host failure'); try { await run(console.log,{delayed: async () => {throw error;}}); process.exitCode=2; } catch(e) { if(e!==error)throw e; console.log(e.message); }",
    );
    assert!(
        out.status.success(),
        "{}",
        String::from_utf8_lossy(&out.stderr)
    );
    assert_eq!(String::from_utf8(out.stdout).unwrap(), "host failure\n");
}

#[test]
fn deep_recursion_uses_trampoline() {
    let out = run_host(
        &r#"fn count(n: i64): i64 ! {div} { if n == 0 { 0 } else { count(n - 1) + 1 } }
show(&count(20000))"#
            .to_string(),
        "await run();",
    );
    assert!(
        out.status.success(),
        "{}",
        String::from_utf8_lossy(&out.stderr)
    );
    assert_eq!(String::from_utf8(out.stdout).unwrap(), "20000\n");
}

#[test]
fn generation_modes_and_invalid_combinations() {
    let dir = directory();
    let input = dir.join("input.taut");
    fs::write(&input, r#"show(&42)"#).unwrap();
    for target in ["node", "browser"] {
        let output = dir.join(target);
        let out = Command::new(env!("CARGO_BIN_EXE_tauto"))
            .args(["build", "--emit", "javascript", "--target", target, "-o"])
            .arg(&output)
            .arg(&input)
            .output()
            .unwrap();
        assert!(
            out.status.success(),
            "{}",
            String::from_utf8_lossy(&out.stderr)
        );
        let entry = fs::read_to_string(output.join("main.mjs")).unwrap();
        assert_eq!(entry.contains("process."), target == "node");
        assert!(entry.contains(if target == "node" {
            "await runUntilIdle(run(console.log,externs,"
        } else {
            "await run(console.log,externs,"
        }));
        let out = Command::new("node")
            .arg(output.join("main.mjs"))
            .output()
            .unwrap();
        assert!(
            out.status.success(),
            "{}",
            String::from_utf8_lossy(&out.stderr)
        );
        assert_eq!(String::from_utf8(out.stdout).unwrap(), "42\n");
    }
    for args in [
        vec!["run", "--backend", "javascript", "--target", "browser"],
        vec!["build", "--backend", "javascript", "--target", "invalid"],
        vec!["build", "--backend", "rust", "--target", "node"],
    ] {
        let out = Command::new(env!("CARGO_BIN_EXE_tauto"))
            .args(args)
            .arg(&input)
            .output()
            .unwrap();
        assert_eq!(out.status.code(), Some(2));
    }
    fs::remove_dir_all(dir).unwrap();
}

#[test]
fn direct_handler_cannot_silently_suspend() {
    // A direct arm cannot wait, so the rows refuse the program before it runs.
    let error = tauto::nir::compile_javascript(
        r#"extern { fn delayed(n: i64): i64 ! {wait} }
effect ask(): i64 direct
let n := handle { perform ask() } with { ask(), k => k(delayed(1)) }
show(&n)"#,
    )
    .err()
    .expect("a wait in a direct arm is refused");
    assert!(
        format!("{error:?}").contains("rows-arm-not-direct"),
        "{error:?}"
    );
}

#[test]
fn declaration_output_is_opt_in_and_matches_esm_entry_points() {
    let dir = directory();
    let input = dir.join("input.taut");
    fs::write(&input, r#"show(&42)"#).unwrap();
    for target in ["node", "browser"] {
        for enabled in [false, true] {
            let output = dir.join(format!("{target}-{enabled}"));
            let mut command = Command::new(env!("CARGO_BIN_EXE_tauto"));
            command
                .args(["build", "--emit", "javascript", "--target", target, "-o"])
                .arg(&output);
            if enabled {
                command.arg("--declarations");
            }
            let result = command.arg(&input).output().unwrap();
            assert!(
                result.status.success(),
                "{}",
                String::from_utf8_lossy(&result.stderr)
            );
            assert_eq!(output.join("program.d.mts").exists(), enabled);
            assert_eq!(output.join("main.d.mts").exists(), enabled);
            if enabled {
                let types = fs::read_to_string(output.join("program.d.mts")).unwrap();
                assert!(types.contains("export declare function run("));
                assert!(types.contains("): Promise<null>;"));
                assert_eq!(
                    fs::read_to_string(output.join("main.d.mts")).unwrap(),
                    "export {};\n"
                );
                // An opt-out rebuild cannot leave stale type signatures beside new code.
                let rebuilt = Command::new(env!("CARGO_BIN_EXE_tauto"))
                    .args(["build", "--backend", "javascript", "--target", target, "-o"])
                    .arg(&output)
                    .arg(&input)
                    .output()
                    .unwrap();
                assert!(
                    rebuilt.status.success(),
                    "{}",
                    String::from_utf8_lossy(&rebuilt.stderr)
                );
                assert!(!output.join("program.d.mts").exists());
                assert!(!output.join("main.d.mts").exists());
            }
            let result = Command::new("node")
                .arg(output.join("main.mjs"))
                .output()
                .unwrap();
            assert!(
                result.status.success(),
                "{}",
                String::from_utf8_lossy(&result.stderr)
            );
            assert_eq!(String::from_utf8(result.stdout).unwrap(), "42\n");
        }
    }
    for args in [
        vec!["build", "--backend", "rust", "--declarations"],
        vec!["run", "--backend", "javascript", "--declarations"],
    ] {
        let result = Command::new(env!("CARGO_BIN_EXE_tauto"))
            .args(args)
            .arg(&input)
            .output()
            .unwrap();
        assert_eq!(result.status.code(), Some(2));
    }
    fs::remove_dir_all(dir).unwrap();
}

#[test]
fn declarations_describe_async_host_and_adapted_callback_values() {
    let source = r#"extern { fn host(n: i64, callback: (i64) -> i64): i64 ! {wait} }
fn increment(n: i64): i64 { n + 1 }
show(&host(40, increment))"#;
    let pkg = tauto::nir::compile_javascript(source).unwrap();
    let declarations = tauto_jsgen::generate_declarations(&pkg).unwrap();
    assert!(declarations.contains("\"host\": (arg0: bigint, arg1: ((arg0: bigint) => bigint | Promise<bigint>)) => bigint | PromiseLike<bigint>"));
    let out = run_host(
        source,
        "await run(console.log, {host: async (n, callback) => (await callback(n)) + 1n});",
    );
    assert!(
        out.status.success(),
        "{}",
        String::from_utf8_lossy(&out.stderr)
    );
    assert_eq!(String::from_utf8(out.stdout).unwrap(), "42\n");
}

/// A top level that reaches only `wait` needs no host handler, so the browser
/// target, which has no host primitives, builds it.
#[test]
fn browser_builds_a_top_level_that_waits() {
    let dir = directory();
    let input = dir.join("input.taut");
    let output = dir.join("out");
    fs::write(
        &input,
        r#"import std::builtin::host { wait }

fn start(): Unit ! {div, wait} {
  #()
}

start()
show(&1)"#,
    )
    .unwrap();
    for target in ["node", "browser"] {
        let out = Command::new(env!("CARGO_BIN_EXE_tauto"))
            .args(["build", "--backend", "javascript", "--target", target, "-o"])
            .arg(&output)
            .arg(&input)
            .output()
            .unwrap();
        assert!(
            out.status.success(),
            "{target}: {}",
            String::from_utf8_lossy(&out.stderr)
        );
        assert!(output.join("main.mjs").exists());
        if target == "node" {
            let out = Command::new("node")
                .arg(output.join("main.mjs"))
                .output()
                .unwrap();
            assert_eq!(String::from_utf8(out.stdout).unwrap(), "1\n");
        }
    }
    fs::remove_dir_all(dir).unwrap();
}

// A parser that the program reads ahead of time is what `syn_load` reads from its text:
// with `TAUTO_JS_SYNTAX_COMPARE` the program makes both and stops if they differ.
#[test]
fn a_parser_read_ahead_of_time_is_what_its_text_reads() {
    let dir = directory();
    let input = dir.join("input.taut");
    fs::write(
        &input,
        r#"import std::builtin::macro

syntax!(math, ```par
%start Eqn
%title "math"
%%
Eqn: Sum Equals Sum;
Sum: Term { Plus Term };
Term: Num | Paren;
Paren: LParen Sum RParen;
Num: /[0-9]+/;
Equals: '=';
Plus: '+';
LParen: '(';
RParen: ')';
```) => struct Eqn, struct Paren, struct Sum, struct Sum_Rep1, enum Term, fn parse
show(&math::parse("(1+2)=3"))
show(&math::parse("1+="))
"#,
    )
    .unwrap();
    let generated = Command::new(env!("CARGO_BIN_EXE_tauto"))
        .args(["syntax", "gen"])
        .arg(&dir)
        .output()
        .unwrap();
    assert!(
        generated.status.success(),
        "{}",
        String::from_utf8_lossy(&generated.stderr)
    );
    let run = |compare: bool| {
        let mut command = Command::new(env!("CARGO_BIN_EXE_tauto"));
        command.args(["run", "--backend", "javascript", "-o"]);
        command
            .arg(dir.join(if compare { "compared" } else { "plain" }))
            .arg(&input);
        if compare {
            command.env("TAUTO_JS_SYNTAX_COMPARE", "1");
        }
        let out = command.output().unwrap();
        assert!(
            out.status.success(),
            "{}",
            String::from_utf8_lossy(&out.stderr)
        );
        String::from_utf8(out.stdout).unwrap()
    };
    let plain = run(false);
    assert_eq!(run(true), plain);
    fs::remove_dir_all(dir).unwrap();
}
