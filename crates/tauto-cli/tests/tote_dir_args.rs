//! `fmt`, `lint` and `proof-status` given a tote directory, as `check` is: the manifest is read
//! first, then every `.taut` under it is taken in name order, except under `.tauto/`.
//!
//! These are command-line behaviours (arguments, exit status, which files are touched), which a
//! test-suite case does not express.

use std::path::Path;
use std::process::Command;

fn tauto(args: &[&str]) -> std::process::Output {
    Command::new(env!("CARGO_BIN_EXE_tauto"))
        .env("TAUTO_LANG", "en")
        .env("TAUTO_OFFLINE", "1")
        .args(args)
        .output()
        .unwrap()
}

fn tote(name: &str, manifest: &str) -> std::path::PathBuf {
    let dir = std::env::temp_dir().join(format!("tauto-tote-dir-{name}-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(dir.join("src")).unwrap();
    std::fs::create_dir_all(dir.join(".tauto")).unwrap();
    std::fs::write(dir.join("Tauto.eure"), manifest).unwrap();
    // Not laid out: odd spacing.
    std::fs::write(dir.join("src/b.taut"), "fn   b( ):Nat   {   1   }\n").unwrap();
    std::fs::write(dir.join("src/a.taut"), "fn a(): Nat { 1 }\n").unwrap();
    std::fs::write(dir.join(".tauto/cache.taut"), "fn   c( ):Nat   {   1   }\n").unwrap();
    dir
}

const MANIFEST: &str = "package {\n  name = \"sample\"\n  version = \"0.1.0\"\n}\n";

fn read(path: &Path) -> String {
    std::fs::read_to_string(path).unwrap()
}

#[test]
fn fmt_takes_a_tote_directory() {
    let dir = tote("fmt", MANIFEST);
    let d = dir.to_str().unwrap();
    let out = tauto(&["fmt", "--check", d]);
    let shown = String::from_utf8_lossy(&out.stdout);
    assert_eq!(out.status.code(), Some(1), "{shown}");
    assert!(shown.contains("b.taut"), "{shown}");
    assert!(!shown.contains("a.taut"), "{shown}");
    assert!(!shown.contains(".tauto"), "{shown}");
    // Without --check the files under it are laid out; `.tauto/` is left alone.
    assert_eq!(tauto(&["fmt", d]).status.code(), Some(0));
    assert_eq!(read(&dir.join("src/b.taut")), "fn b():Nat { 1 }\n");
    assert_eq!(
        read(&dir.join(".tauto/cache.taut")),
        "fn   c( ):Nat   {   1   }\n"
    );
    assert_eq!(tauto(&["fmt", "--check", d]).status.code(), Some(0));
    std::fs::remove_dir_all(&dir).unwrap();
}

#[test]
fn a_manifest_that_does_not_read_is_the_same_error_for_each_command() {
    let dir = tote("manifest", "package {\n  name = \n");
    let d = dir.to_str().unwrap();
    let mut messages = Vec::new();
    for args in [
        vec!["fmt", "--check", d],
        vec!["lint", d],
        vec!["proof-status", d],
    ] {
        let out = tauto(&args);
        assert_eq!(out.status.code(), Some(2), "{args:?}");
        assert!(out.stdout.is_empty(), "{args:?}");
        messages.push(String::from_utf8(out.stderr).unwrap());
    }
    assert!(messages[0].contains("Tauto.eure"), "{messages:?}");
    assert!(messages.windows(2).all(|w| w[0] == w[1]), "{messages:?}");
    std::fs::remove_dir_all(&dir).unwrap();
}

#[test]
fn a_directory_without_a_manifest_is_still_walked() {
    let dir = tote("plain", MANIFEST);
    std::fs::remove_file(dir.join("Tauto.eure")).unwrap();
    let out = tauto(&["fmt", "--check", dir.to_str().unwrap()]);
    assert_eq!(out.status.code(), Some(1));
    assert!(String::from_utf8_lossy(&out.stdout).contains("b.taut"));
    std::fs::remove_dir_all(&dir).unwrap();
}
