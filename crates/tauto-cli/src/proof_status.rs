//! `tauto proof-status [PATH] [--json] [--strict]`: how far the proofs of the
//! `.taut` files under PATH have come (`tauto::proof_status`).
use std::path::PathBuf;
use std::process::ExitCode;

use tauto::proof_status::{self, Breach, Status};

use crate::i18n;

const USAGE: &str = "tauto proof-status [PATH] [--json] [--strict]";

pub fn command(args: &[String]) -> ExitCode {
    let mut json = false;
    let mut strict = false;
    let mut path = None;
    for a in args {
        match a.as_str() {
            "--json" => json = true,
            "--strict" => strict = true,
            a if a.starts_with('-') => return usage(),
            a if path.is_none() => path = Some(PathBuf::from(a)),
            _ => return usage(),
        }
    }
    let path = path.unwrap_or_else(|| PathBuf::from("."));
    // A tote's manifest is read first, as `fmt` and `lint` read it.
    if path.is_dir()
        && let Err(error) = crate::dir_taut_files(&path)
    {
        eprintln!("{}: {error}", path.display());
        return ExitCode::from(2);
    }
    let status = proof_status::status(&path);
    if json {
        println!("{}", status.json(strict).render());
    } else {
        print!("{}", text(&status));
    }
    for b in status.breaches(strict) {
        eprintln!("{}", breach(b, &status));
    }
    ExitCode::from(status.exit_code(strict))
}

fn usage() -> ExitCode {
    eprintln!("{}", i18n::t!("proof-status-usage", usage = USAGE));
    ExitCode::from(2)
}

fn breach(b: Breach, s: &Status) -> String {
    let t = &s.total;
    match b {
        Breach::NoFiles => i18n::t!("proof-status-no-files"),
        Breach::Failed => i18n::t!("proof-status-breach-failed", failed = t.failed),
        Breach::Unread => i18n::t!("proof-status-breach-unread", unread = s.unread().len()),
        Breach::Axioms => i18n::t!(
            "proof-status-breach-axioms",
            axioms = t.axioms.iter().cloned().collect::<Vec<_>>().join(", ")
        ),
        Breach::Incomplete => i18n::t!("proof-status-breach-incomplete", holes = t.holes),
        Breach::Skipped => i18n::t!("proof-status-breach-skipped", skipped = t.skipped),
    }
}

fn text(s: &Status) -> String {
    let t = &s.total;
    let axioms: Vec<_> = t.axioms.iter().map(String::as_str).collect();
    let mut out = i18n::t!(
        "proof-status-counts",
        files = s.files.len(),
        ok = t.ok,
        incomplete = t.incomplete,
        holes = t.holes,
        failed = t.failed,
        skipped = t.skipped
    );
    out.push('\n');
    out.push_str(&i18n::t!(
        "proof-status-axioms",
        axioms = if axioms.is_empty() {
            i18n::t!("proof-status-none")
        } else {
            axioms.join(", ")
        }
    ));
    out.push('\n');
    out.push_str(&i18n::t!("proof-status-externs", externs = t.externs));
    out.push('\n');
    for f in s.unread() {
        out.push_str(&i18n::t!("proof-status-unread", file = f));
        out.push('\n');
    }
    out
}
