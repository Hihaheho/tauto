//! Constructor identity is the owning type and index, not a short name.
use std::process::Command;
use tauto_rustgen::{Bindings, Options, Sources, workspace};

fn compare(source: &str, tag: &str) {
    let expected = tauto::exec::run(source)
        .unwrap()
        .stdout;
    let pkg = tauto::nir::compile(source).unwrap();
    let dir = std::env::temp_dir().join(format!("tauto-constructors-{tag}-{}", std::process::id()));
    let ws = workspace(
        "constructors",
        &pkg,
        &Sources {
            file: "main.taut",
            text: source,
        },
        &Bindings::default(),
        &Options::default(),
    );
    let binary = ws
        .build(
            "constructors",
            &dir.join("generated"),
            &dir.join("target"),
            false,
        )
        .unwrap();
    let out = Command::new(binary).output().unwrap();
    assert!(
        out.status.success(),
        "{}",
        String::from_utf8_lossy(&out.stderr)
    );
    assert_eq!(String::from_utf8(out.stdout).unwrap(), expected);
    if tag != "syntax" {
        let js = tauto_jsgen::generate(&pkg).unwrap() + "\nawait run(console.log, {}, { os_print: s => process.stdout.write(s) });\n";
        let path = dir.join("main.mjs");
        std::fs::write(&path, js).unwrap();
        let out = Command::new("node")
            .arg(path)
            .output()
            .expect("node is required for backend parity");
        assert!(
            out.status.success(),
            "{}",
            String::from_utf8_lossy(&out.stderr)
        );
        assert_eq!(String::from_utf8(out.stdout).unwrap(), expected);
    }
    std::fs::remove_dir_all(dir).unwrap();
}

#[test]
fn generated_syntax_reuses_empty_and_wildcard_safely() {
    let fixtures =
        std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("../tauto/tests/syntax_fixtures");
    let grammar = std::fs::read_to_string(fixtures.join("shared_constructors.par")).unwrap();
    tauto::syntax::with_search_dirs(vec![fixtures], || {
        let tables = tauto::syntax::load_tables(&grammar).unwrap();
        let source = format!(
            r#"syntax!(reused, ```par
{}```) {}
{}"#,
            grammar,
            tauto::syntax::generated_clause("reused", &tables, false),
            r#"
enum MetadataCollision { SynSpan(i64), SynToken(Text), SynCtx(i64), SynDiag(Text) }
fn first(x: reused::First): u64 ! {overflow} {
  match x { Wildcard(tok) => tok.span.id, Empty { span } => 10 + span.id }
}
fn second(x: reused::Second): u64 ! {overflow} {
  match x { Wildcard(tok) => tok.span.id, Empty { span } => 20 + span.id }
}
fn count(text: Text): u64 ! {overflow} {
  match reused::parse(text) {
    Ok(root) => first(root.first) + second(root.second)
    Err(diag) => 100 + diag.at
  }
}
show(&count("*:*"))
show(&count(":"))
show(&count("*:"))
show(&count(":*"))
show(&count("*"))
"#
        );
        compare(&source, "syntax");
    });
}

#[test]
fn javascript_externs_keep_the_owner_discriminator() {
    let source = r#"
enum Left { Same(Text) }
enum Right { Same(Text) }
extern { fn echo(value: Left): Left
fn right(): Right }
let value: Left := Same("日本語")
let left := echo(value)
show(&(match left { Same(text) => text }))
show(&(match right() { Same(text) => text }))
"#;
    let pkg = tauto::nir::compile(source).unwrap();
    let declarations = tauto_jsgen::generate_declarations(&pkg).unwrap();
    assert!(declarations.contains("owner: \"Left\""));
    assert!(declarations.contains("owner: \"Right\""));
    let js = tauto_jsgen::generate(&pkg).unwrap();
    let dir = std::env::temp_dir().join(format!("tauto-constructor-js-{}", std::process::id()));
    std::fs::create_dir_all(&dir).unwrap();
    let path = dir.join("main.mjs");
    std::fs::write(
        &path,
        format!(
            r#"{js}
await run(console.log, {{
  echo: value => JSON.parse(JSON.stringify(value)),
  right: () => ({{owner:'Right',tag:'Same',names:[null],fields:['host'],struct:false}})
}}, {{ os_print: s => process.stdout.write(s) }});
"#
        ),
    )
    .unwrap();
    let out = Command::new("node").arg(&path).output().unwrap();
    assert!(
        out.status.success(),
        "{}",
        String::from_utf8_lossy(&out.stderr)
    );
    assert_eq!(
        String::from_utf8(out.stdout).unwrap(),
        "\"日本語\"\n\"host\"\n"
    );
    std::fs::write(&path, format!(r#"{js}
await run(console.log, {{echo:v=>v,right:()=>({{tag:'Same',names:[null],fields:['legacy'],struct:false}})}}, {{ os_print: s => process.stdout.write(s) }});
"#)).unwrap();
    let out = Command::new("node").arg(&path).output().unwrap();
    assert!(!out.status.success());
    assert!(String::from_utf8_lossy(&out.stderr).contains("requires an owner type"));
    std::fs::remove_dir_all(dir).unwrap();
}

#[test]
fn expected_owner_checks_linear_fields() {
    tauto_messages::install();
    for name in [
        "constructor-linear-owner-order-1",
        "constructor-linear-owner-order-2",
    ] {
        let source = tauto_case_inputs::source("backend-contracts.eure", name);
        let program = tauto::surface::parse_program_as_written(&source).unwrap();
        let types = tauto::types::check_program(&program);
        assert!(types.errors.is_empty(), "{:?}", types.errors);
        let errors = tauto::lin::check_lin_program(&program).unwrap();
        assert!(
            errors
                .iter()
                .any(|e| e.message.to_string().contains("drops a linear Token")),
            "{errors:?}"
        );
    }
}

#[test]
fn syntax_metadata_structs_keep_their_owner_in_macro_conversion() {
    let dir = std::env::temp_dir().join(format!("tauto-constructor-macro-{}", std::process::id()));
    std::fs::create_dir_all(&dir).unwrap();
    let library = dir.join("macro.taut");
    let entry = dir.join("main.taut");
    std::fs::write(
        &library,
        r#"
enum Other { SynSpan(i64), SynToken(Text), SynCtx(i64), SynDiag(Text) }
pub macro fn keep(e: SynExpr): SynExpr { e }
"#,
    )
    .unwrap();
    std::fs::write(&entry, r#"show(&(keep!(42)))"#).unwrap();
    let loaded = tauto::program::load_files(&[library, entry]).unwrap();
    let out = tauto::exec::run_loaded_with(&loaded, 1_000_000, Default::default()).unwrap();
    assert_eq!(out.stdout, "42\n");
    std::fs::remove_dir_all(dir).unwrap();
}
