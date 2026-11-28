//! Every `cargo build` of a generated crate passes `--locked`, also without a
//! tote's `Cargo.lock`: the build resolves the workspace's own lock first.
//! A failed locked build runs once, returns Cargo's error and leaves the lock
//! as it was; `--update-lock` writes the project lock back only when
//! resolving it succeeds. It keeps the versions already in the lock
//! (`cargo tree`, never `cargo update`) and resolves only missing packages.
//!
//! This checks the arguments Tauto gives the Cargo it runs, which a
//! test-suite case cannot observe (a case sees a program's output, not the
//! build tool's command line).
#![cfg(unix)]

use std::os::unix::fs::PermissionsExt;
use std::path::PathBuf;
use std::process::Command;
use tauto_rustgen::{Lock, Workspace};

#[test]
fn locked_builds_never_rewrite_a_lock() {
    let root = std::env::temp_dir().join(format!("tauto-build-locked-{}", std::process::id()));
    std::fs::create_dir(&root).unwrap();
    let real = std::env::var("CARGO").unwrap_or_else(|_| "cargo".into());
    let trace = root.join("calls");
    let wrapper = root.join("cargo");
    std::fs::write(
        &wrapper,
        format!(
            r#"#!/bin/sh
echo "cargo $*" >> '{}'
case "$1" in
build)
    if test -f "$TAUTO_LOCKED_TEST_ROOT/reject"; then
        echo 'minimum age: package is too new' >&2
        exit 1
    fi ;;
update)
    echo "update must not run" >&2; exit 3 ;;
tree)
    if test -f "$TAUTO_LOCKED_TEST_ROOT/project.lock"; then
        cmp "$TAUTO_LOCKED_TEST_ROOT/project.lock" "$TAUTO_LOCKED_TEST_ROOT/ws/Cargo.lock" || exit 2
    fi
    if test -f "$TAUTO_LOCKED_TEST_ROOT/reject"; then exit 1; fi ;;
esac
exec '{real}' "$@"
"#,
            trace.display()
        ),
    )
    .unwrap();
    std::fs::set_permissions(&wrapper, std::fs::Permissions::from_mode(0o755)).unwrap();
    let output = Command::new(std::env::current_exe().unwrap())
        .args(["--exact", "build_locked_child", "--ignored", "--nocapture"])
        .env("TAUTO_LOCKED_TEST_ROOT", &root)
        .env("CARGO", &wrapper)
        .output()
        .unwrap();
    let calls = std::fs::read_to_string(&trace).unwrap_or_default();
    let _ = std::fs::remove_dir_all(&root);
    assert!(
        output.status.success(),
        "{}\n{}",
        String::from_utf8_lossy(&output.stdout),
        String::from_utf8_lossy(&output.stderr)
    );
    let builds: Vec<_> = calls
        .lines()
        .filter(|l| l.starts_with("cargo build"))
        .collect();
    assert!(!builds.is_empty(), "no cargo build ran:\n{calls}");
    for b in builds {
        assert!(b.split(' ').any(|a| a == "--locked"), "no --locked: {b}");
    }
}

#[test]
#[ignore = "subprocess helper with a private Cargo"]
fn build_locked_child() {
    let root = PathBuf::from(std::env::var_os("TAUTO_LOCKED_TEST_ROOT").unwrap());
    let files = vec![
        ("Cargo.toml".into(), "[package]\nname = \"locked-pkg\"\nversion = \"0.1.0\"\nedition = \"2024\"\n[workspace]\n".into()),
        ("src/main.rs".into(), "fn main() {}\n".into()),
    ];
    let dir = root.join("ws");
    let workspace = Workspace { files };
    let target = root.join("target");
    let build = |lock: Option<&Lock>| {
        workspace.build_with_observer("locked-pkg", &dir, &target, true, None, lock, |_| {})
    };
    build(None).unwrap();
    let inner = dir.join("Cargo.lock");
    let original = std::fs::read(&inner).unwrap();
    let reject = root.join("reject");
    std::fs::write(&reject, "").unwrap();
    let trace = root.join("calls");
    std::fs::write(&trace, "").unwrap();
    let error = build(None).unwrap_err();
    assert!(error.contains("minimum age: package is too new"), "{error}");
    assert_eq!(std::fs::read(&inner).unwrap(), original);
    let calls = std::fs::read_to_string(&trace).unwrap();
    assert_eq!(
        calls
            .lines()
            .filter(|s| s.starts_with("cargo build"))
            .count(),
        1
    );
    assert!(!calls.contains("cargo tree"));

    let project = Lock {
        file: root.join("project.lock"),
        update: true,
    };
    let mut marked = b"# Existing project lock\n".to_vec();
    marked.extend_from_slice(&original);
    std::fs::write(&project.file, &marked).unwrap();
    assert!(build(Some(&project)).is_err());
    assert_eq!(std::fs::read(&project.file).unwrap(), marked);
    std::fs::remove_file(reject).unwrap();
    build(Some(&project)).unwrap();
    let calls = std::fs::read_to_string(trace).unwrap();
    assert!(calls.contains("cargo tree"), "{calls}");
    assert!(!calls.contains("cargo update"), "{calls}");
}
