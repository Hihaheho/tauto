//! Embeds the commit the binary is built from, so that `tauto --version` tells builds with the
//! same version number apart. Outside a git checkout (a published crate) nothing is embedded.

use std::path::PathBuf;
use std::process::Command;

fn git(args: &[&str]) -> Option<String> {
    let out = Command::new("git").args(args).output().ok()?;
    out.status
        .success()
        .then(|| String::from_utf8_lossy(&out.stdout).trim().to_string())
}

fn main() {
    println!("cargo:rerun-if-changed=build.rs");
    if let Some(git_dir) = git(&["rev-parse", "--absolute-git-dir"]) {
        let git_dir = PathBuf::from(git_dir);
        println!("cargo:rerun-if-changed={}", git_dir.join("HEAD").display());
        println!("cargo:rerun-if-changed={}", git_dir.join("index").display());
        if let Some(head) = git(&["symbolic-ref", "-q", "HEAD"]) {
            println!("cargo:rerun-if-changed={}", git_dir.join(head).display());
        }
    }
    let commit = git(&["rev-parse", "HEAD"]).filter(|c| c.len() >= 7);
    if let Some(commit) = commit {
        let date = git(&["show", "-s", "--format=%cs", "HEAD"]).unwrap_or_default();
        // Tracked files that differ from HEAD; untracked files do not count.
        let dirty =
            git(&["status", "--porcelain", "--untracked-files=no"]).is_some_and(|s| !s.is_empty());
        println!("cargo:rustc-env=TAUTO_BUILD_COMMIT={commit}");
        println!("cargo:rustc-env=TAUTO_BUILD_DATE={date}");
        println!("cargo:rustc-env=TAUTO_BUILD_DIRTY={dirty}");
    }
}
