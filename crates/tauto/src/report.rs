//! What `tauto check`, `goals`, `try` and `fill` tell a reader (or an AI that
//! writes a proof one step at a time): the verdicts of a file's declarations,
//! the goals of its holes, and a candidate for a hole checked without writing
//! it. Nothing here decides anything; the kernel's verdicts are only laid out,
//! as text or as JSON (`--json`).

use crate::program::Standard as _;
use crate::surface::Name;
use std::collections::{BTreeMap, BTreeSet};
use std::path::{Path, PathBuf};
use tauto_message::{Message, msg};

use crate::check::{self, Diagnostic, FileEntry, HoleGoal, LibEntry, Verdict, describe, free_vars};
use crate::surface::{Stmt, SurfaceTerm, TermKind};

/// A JSON value; the output is small, so it is built by hand.
pub enum Json {
    Null,
    Bool(bool),
    Num(usize),
    Str(String),
    Arr(Vec<Json>),
    Obj(Vec<(&'static str, Json)>),
}

impl Json {
    pub fn render(&self) -> String {
        let mut out = String::new();
        self.write(&mut out);
        out
    }

    fn write(&self, out: &mut String) {
        match self {
            Json::Null => out.push_str("null"),
            Json::Bool(b) => out.push_str(if *b { "true" } else { "false" }),
            Json::Num(n) => out.push_str(&n.to_string()),
            Json::Str(s) => {
                out.push('"');
                for c in s.chars() {
                    match c {
                        '"' => out.push_str("\\\""),
                        '\\' => out.push_str("\\\\"),
                        '\n' => out.push_str("\\n"),
                        '\r' => out.push_str("\\r"),
                        '\t' => out.push_str("\\t"),
                        c if (c as u32) < 0x20 => out.push_str(&format!("\\u{:04x}", c as u32)),
                        c => out.push(c),
                    }
                }
                out.push('"');
            }
            Json::Arr(items) => {
                out.push('[');
                for (i, item) in items.iter().enumerate() {
                    if i > 0 {
                        out.push(',');
                    }
                    item.write(out);
                }
                out.push(']');
            }
            Json::Obj(fields) => {
                out.push('{');
                for (i, (key, value)) in fields.iter().enumerate() {
                    if i > 0 {
                        out.push(',');
                    }
                    Json::Str((*key).to_string()).write(out);
                    out.push(':');
                    value.write(out);
                }
                out.push('}');
            }
        }
    }
}

fn s(text: impl ToString) -> Json {
    Json::Str(text.to_string())
}

/// A term as a tree: each node has a `kind` (`var`, `nat`, `text`, `bool`,
/// `app`, `pi`, `exists`, `lam`, `hole`), and what it holds under the names
/// of [`TermKind`]'s fields. A name that starts with `?` is an unknown that
/// nothing fixed. Syntax the kernel does not read is `other`, with its text.
/// The operators are applications of a variable (`a + b` is `app` of `+`),
/// as in the surface AST.
pub fn term_json(t: &SurfaceTerm) -> Json {
    let node = |kind: &'static str, mut rest: Vec<(&'static str, Json)>| {
        let mut fields = vec![("kind", s(kind))];
        fields.append(&mut rest);
        Json::Obj(fields)
    };
    match &*t.kind {
        TermKind::Var(n) => node("var", vec![("name", s(n))]),
        TermKind::Nat(n) => node("nat", vec![("value", s(n))]),
        TermKind::Text(n) => node("text", vec![("value", s(n))]),
        TermKind::Bool(b) => node("bool", vec![("value", Json::Bool(*b))]),
        TermKind::Hole(n) => node("hole", vec![("name", s(n))]),
        TermKind::App {
            function,
            arguments,
        } => node(
            "app",
            vec![
                ("function", term_json(function)),
                (
                    "arguments",
                    Json::Arr(arguments.iter().map(term_json).collect()),
                ),
            ],
        ),
        TermKind::Pi {
            params,
            result,
            effects,
            ..
        } => {
            let params = params
                .iter()
                .map(|(n, d)| {
                    let mut f = Vec::new();
                    // An anonymous parameter is named `_'N` inside the kernel.
                    if let Some(n) = n
                        .as_ref()
                        .filter(|n| n.as_str() != "_" && !n.starts_with("_'"))
                    {
                        f.push(("name", s(n)));
                    }
                    f.push(("type", term_json(d)));
                    Json::Obj(f)
                })
                .collect();
            let mut f = vec![("params", Json::Arr(params)), ("result", term_json(result))];
            if let Some(e) = effects {
                f.push(("effects", Json::Arr(e.iter().map(s).collect())));
            }
            node("pi", f)
        }
        TermKind::Exists {
            binder,
            domain,
            body,
            ..
        } => node(
            "exists",
            vec![
                ("binder", s(binder)),
                ("domain", term_json(domain)),
                ("body", term_json(body)),
            ],
        ),
        TermKind::Lam { params, body, .. } => node(
            "lam",
            vec![
                ("params", Json::Arr(params.iter().map(s).collect())),
                ("body", term_json(body)),
            ],
        ),
        _ => node("other", vec![("text", s(describe(t)))]),
    }
}

/// `name` and its type, as text and as a tree.
fn typed(
    fields: &mut Vec<(&'static str, Json)>,
    text: &'static str,
    tree: &'static str,
    t: &SurfaceTerm,
) {
    fields.push((text, s(describe(t))));
    fields.push((tree, term_json(t)));
}

/// The overall answer: `Failed` if anything is wrong, else `Incomplete` if a
/// hole is left, else `Ok`.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Status {
    Ok,
    Incomplete,
    Failed,
}

impl Status {
    pub fn name(self) -> &'static str {
        match self {
            Status::Ok => "ok",
            Status::Incomplete => "incomplete",
            Status::Failed => "failed",
        }
    }
}

#[derive(Clone)]
pub struct Hole {
    pub file: PathBuf,
    pub declaration: String,
    pub goal: HoleGoal,
}

/// A file's declarations checked, with the text of every file they came from.
pub struct Report {
    /// The requested file. Runtime entries can follow the last kernel entry.
    entry_file: Option<PathBuf>,
    pub entries: Vec<FileEntry>,
    pub expansions: Vec<check::ExpansionInfo>,
    pub library: Vec<LibEntry>,
    pub timings: Vec<check::Timing>,
    /// What is never used or never runs in the files checked as one's own
    /// (`crate::deadcode`, and the `match` arms no value reaches). A warning
    /// does not change the status.
    pub warnings: Vec<FileWarning>,
    sources: BTreeMap<PathBuf, String>,
    /// The statements of the user's files as the check read them, after
    /// macros are expanded, with the offset the file's spans start at: what
    /// a macro makes is trusted as what is written is.
    expanded: BTreeMap<PathBuf, (u32, Vec<Stmt>)>,
    source_names: crate::read::SourceNames,
}

/// One thing `tauto check` shows a person ([`Report::problems`]): its
/// severity (`error`, `incomplete`, `warning[CODE]`), the file it is in with
/// that file's text, the bytes it covers, what is wrong, the label written
/// after the carets, and the notes below.
pub struct Problem<'a> {
    pub severity: String,
    /// What kind of problem it is, the same in every language: the id of an
    /// error's message (none for one that is only text), `hole` or
    /// `uses-incomplete` for an unfinished proof, a warning's code.
    pub code: String,
    pub file: &'a Path,
    pub source: &'a str,
    pub span: Option<tauto_parol::Span>,
    pub message: String,
    pub label: String,
    pub notes: Vec<String>,
}

/// A warning with the file it is in.
#[derive(Debug, Clone, PartialEq)]
pub struct FileWarning {
    pub file: PathBuf,
    pub warning: crate::deadcode::Warning,
}

/// The warnings `crate::deadcode` and `crate::confusable` find in the file `path` of text `source`;
/// a file that does not read has none (the checker says why).
fn dead_code(path: &Path, source: &str, runs_alone: bool) -> Vec<FileWarning> {
    let file = crate::program::canonical_path(path);
    let mut warnings = crate::deadcode::analyze(path, source, runs_alone).unwrap_or_default();
    warnings.extend(crate::confusable::warnings(source));
    warnings
        .into_iter()
        .map(|warning| FileWarning {
            file: file.clone(),
            warning,
        })
        .collect()
}

/// The file and offset as written of a program span: follow macro origin, then
/// subtract that file's `base`. Spans macros made are not offsets in any one
/// file's text until this is done.
fn written_place(loaded: &crate::program::Loaded, mut at: u32) -> Option<(PathBuf, u32)> {
    while let Some((written, _)) = loaded.spans.origin(at) {
        at = written;
    }
    let file = loaded.files.iter().rev().find(|f| f.base <= at)?;
    Some((
        crate::program::canonical_path(&file.path),
        at - file.base,
    ))
}

/// Unused markers on declarations macros made: the as-written pass does not
/// see them. Findings already present (same code, span, and message) are kept.
/// Expanded stmt spans are program offsets (file `base`, or macro origin); they
/// are placed in a source file before they become `FileWarning`s.
fn merge_expanded_dead_code(
    warnings: &mut Vec<FileWarning>,
    stmts: &[Stmt],
    runs_alone: bool,
    loaded: &crate::program::Loaded,
) {
    for warning in crate::deadcode::analyze_stmts(stmts, runs_alone) {
        // A name a pattern of a macro's output binds is not the author's to
        // mark with `^`: it would be reported at the macro call.
        let pattern = warning.message.id == "tauto-dead-binding"
            && matches!(warning.message.get("what"),
                Some(tauto_message::Value::Text(w)) if w == "pattern");
        if pattern && loaded.spans.origin(warning.span.start).is_some() {
            continue;
        }
        let Some((file, start)) = written_place(loaded, warning.span.start) else {
            continue;
        };
        let len = warning.span.end.saturating_sub(warning.span.start);
        let span = tauto_parol::Span::new(start, start + len);
        if warnings.iter().any(|w| {
            w.file == file
                && w.warning.code == warning.code
                && w.warning.span == span
                && w.warning.message == warning.message
        }) {
            continue;
        }
        warnings.push(FileWarning {
            file,
            warning: crate::deadcode::Warning {
                span,
                ..warning
            },
        });
    }
}

/// Warnings for one source revision, including declarations generated by
/// expansion. The supplied statements have their original program offsets.
fn file_warnings(
    path: &Path,
    source: &str,
    alone: bool,
    expansion: Option<(&crate::program::Loaded, &[Stmt])>,
) -> Vec<FileWarning> {
    let mut warnings = dead_code(path, source, alone);
    if let Some((loaded, stmts)) = expansion {
        merge_expanded_dead_code(&mut warnings, stmts, alone, loaded);
    }
    warnings.sort_by_key(|w| (w.file.clone(), w.warning.span.start));
    warnings
}

/// Warnings for the workspace's current text of the entry file.
pub fn loaded_file_warnings(path: &Path, loaded: &crate::program::Loaded) -> Vec<FileWarning> {
    let own = crate::program::canonical_path(path);
    loaded
        .files
        .iter()
        .zip(&loaded.kernel_files)
        .find(|(file, _)| crate::program::canonical_path(&file.path) == own)
        .map_or_else(Vec::new, |(file, stmts)| {
            let expansion = (!file.is_standard()).then_some((loaded, stmts.as_slice()));
            file_warnings(
                path,
                &file.text,
                lint_runs_alone(path, &file.text),
                expansion,
            )
        })
}

/// The file's own syntax error, as a problem at its place in the file, so that it is shown
/// with the line it is on rather than as a bare `file:line:col: message`.
pub fn syntax_report(path: &Path, text: Option<&str>) -> Option<Report> {
    let own = match text {
        Some(t) => t.to_string(),
        None => std::fs::read_to_string(path).ok()?,
    };
    let error = tauto_parol::parse(&own).errors.into_iter().next()?;
    let file = crate::program::canonicalize(path).unwrap_or_else(|_| path.to_path_buf());
    let span = error
        .span
        .or_else(|| Some(tauto_parol::Span::new(own.len() as u32, own.len() as u32)));
    let entry = FileEntry {
        file: file.clone(),
        entry: check::Entry {
            name: "program".into(),
            verdict: Verdict::Failed(Diagnostic::new(Message::text(error.message), span)),
        },
    };
    Some(Report {
        entry_file: Some(file.clone()),
        entries: vec![entry],
        expansions: Vec::new(),
        library: Vec::new(),
        timings: Vec::new(),
        warnings: Vec::new(),
        sources: BTreeMap::from([(file, own)]),
        expanded: BTreeMap::new(),
        source_names: Default::default(),
    })
}

/// Checks `path` and what it imports; `text` stands for the content of `path`
/// itself when it is given.
pub fn check_report(path: &Path, text: Option<&str>) -> Result<Report, Message> {
    // The file's program is read for the kernel's check and again for what `run` rejects; the
    // second reading goes on from what the first expanded.
    let _kept = crate::program::KeepExpansions::on();
    if let Some(report) = syntax_report(path, text) {
        return Ok(report);
    }
    let (entries, expansions, library, timings, source_names, input) =
        crate::read::check_file_timed_with_names(path, text, true)?;
    let mut sources = BTreeMap::new();
    // The file itself, even when it declares nothing the kernel checks.
    let own = match text {
        Some(t) => Some(t.to_string()),
        None => std::fs::read_to_string(path).ok(),
    };
    if let Some(own) = own {
        sources.insert(
            crate::program::canonicalize(path).unwrap_or_else(|_| path.to_path_buf()),
            own,
        );
    }
    for e in &entries {
        if !sources.contains_key(&e.file) {
            let source = match text {
                Some(t) if e.file == crate::program::canonicalize(path).unwrap_or_default() => {
                    t.to_string()
                }
                _ => crate::stdlib::read(&e.file).unwrap_or_default(),
            };
            sources.insert(e.file.clone(), source);
        }
    }
    let expanded = add_read_files(&mut sources, input.as_ref());
    let mut entries = entries;
    let alone = text.is_none() && runs_alone(path);
    let own_path = crate::program::canonicalize(path).unwrap_or_else(|_| path.to_path_buf());
    let expansion = input
        .as_ref()
        .zip(expanded.get(&own_path))
        .map(|(i, (_, stmts))| (&i.loaded, stmts.as_slice()));
    let mut warnings = sources.get(&own_path).map_or_else(Vec::new, |source| {
        file_warnings(path, source, alone, expansion)
    });
    // What `run` rejects before it runs is rejected here too. The kernel
    // checks the proof language; the program `run` makes of it is checked as
    // Nib only once it is extracted (a `Nat` result put in a `u64` field).
    // A file `run FILE` takes as a program is checked as that program; any
    // other file of a tote with a program is checked as part of the tote's
    // program, for the errors written in it.
    if text.is_none()
        && entries
            .iter()
            .all(|e| !e.entry.failed() && !e.entry.incomplete())
    {
        let own_file = |f: &Path| f == own_path;
        // The files this file's check read: the file and what it imports. An
        // error in what it imports is an error of this file's check too, and
        // a file whose imports do not check does not check.
        let read: std::collections::HashSet<PathBuf> = input
            .as_ref()
            .map(|input| {
                input
                    .loaded
                    .files
                    .iter()
                    .map(|f| crate::program::canonical_path(&f.path))
                    .collect()
            })
            .unwrap_or_default();
        // The program of the file alone is the one its own check has read:
        // it is extracted from that check, not checked a second time.
        let alone = |input: Option<crate::read::ExtractionInput>| match input {
            Some(input) => crate::program::load_extracted_input_with_imports(input, path),
            None => crate::program::load_extracted_in(path),
        };
        let (errors, arms) = if is_program(path) {
            program_errors(path, alone(input), &own_file)
        } else if let Some((dir, main)) = tote_program(&own_path) {
            // A tote whose program reads the same files as this file's check
            // is that program, in another order of files that do not depend
            // on one another: it is read from the check. Otherwise the file is
            // read with the files it imports first, also from its check:
            // reading the tote whole extracts and checks every file of the
            // tote again, for each file that is checked, and does not load at
            // all while another of its files does not check. The tote is read
            // whole only for a file that does not load by itself (one that
            // uses what another file of the tote declares without importing
            // it); its program as a whole is checked when the tote is
            // (`check_tote_report`).
            let same = input.as_ref().is_some_and(|input| {
                crate::program::tote_reads_the_same(&dir, &own_path, &input.loaded)
            });
            let main = main.unwrap_or_else(|| own_path.clone());
            let (errors, arms) = if same {
                program_errors(&main, alone(input), &own_file)
            } else {
                match alone(input) {
                    Ok(loaded) => program_errors(&own_path, Ok(loaded), &own_file),
                    Err(_) => program_errors(&main, crate::program::load_tote_in(&dir), &own_file),
                }
            };
            let errors = errors
                .into_iter()
                .filter(|e| e.file == own_path || read.contains(&e.file))
                .collect();
            (errors, arms)
        } else {
            // A library file alone: what it declares is Nib all the same,
            // and a function the kernel does not check is checked here. A file
            // with nothing to run that rests on axioms (a proof assuming the
            // excluded middle) is not a program that fails to extract: its
            // check says which axioms each declaration rests on, and only
            // running it would be refused for them.
            match alone(input) {
                Err(m) if only_axiom_uses(&m) => (Vec::new(), Vec::new()),
                loaded => program_errors(path, loaded, &own_file),
            }
        };
        entries.extend(errors);
        warnings.extend(arms);
    }
    warnings.sort_by_key(|w| (w.file.clone(), w.warning.span.start));
    Ok(Report {
        entry_file: Some(own_path),
        entries,
        expansions,
        library,
        timings,
        warnings,
        sources,
        expanded,
        source_names,
    })
}

/// [`check_report`] with the text of some files given by `source`
/// ([`crate::program::load_with_source`]): what an editor holds, or files that
/// are not on any disk (a page built for `wasm32-unknown-unknown`). The file
/// is checked as a file alone, as `tauto check FILE` checks one outside a
/// tote: a tote's other files are not read for it.
pub fn check_report_with_source(
    path: &Path,
    source: &crate::program::Source<'_>,
) -> Result<Report, Message> {
    let _kept = crate::program::KeepExpansions::on();
    let own_path = crate::program::canonical_path(path);
    let own = match source(&own_path) {
        Some(text) => text.ok(),
        None => std::fs::read_to_string(path).ok(),
    };
    if let Some(report) = syntax_report(path, own.as_deref()) {
        return Ok(report);
    }
    let (entries, expansions, library, timings, source_names, input) =
        crate::read::check_file_sourced_in(path, source, true)?;
    let mut sources = BTreeMap::new();
    if let Some(own) = &own {
        sources.insert(own_path.clone(), own.clone());
    }
    for e in &entries {
        if !sources.contains_key(&e.file) {
            let text = match source(&e.file) {
                Some(text) => text.unwrap_or_default(),
                None => crate::stdlib::read(&e.file).unwrap_or_default(),
            };
            sources.insert(e.file.clone(), text);
        }
    }
    let expanded = add_read_files(&mut sources, input.as_ref());
    let mut entries = entries;
    let alone = crate::program::is_source_file(path)
        && !own_path
            .ancestors()
            .skip(1)
            .any(|dir| dir.join("Tauto.eure").is_file())
        && own.as_deref().is_some_and(has_statements);
    let expansion = input
        .as_ref()
        .zip(expanded.get(&own_path))
        .map(|(i, (_, stmts))| (&i.loaded, stmts.as_slice()));
    let mut warnings = own.as_ref().map_or_else(Vec::new, |source| {
        file_warnings(path, source, alone, expansion)
    });
    // What `run` rejects before it runs, as `check_report` finds it for a
    // file alone, from the program the check has read.
    if crate::program::is_source_file(path)
        && entries
            .iter()
            .all(|e| !e.entry.failed() && !e.entry.incomplete())
    {
        let loaded = match input {
            Some(input) => crate::program::load_extracted_input(input, path),
            None => crate::program::load_extracted_with_source_in(path, source),
        };
        let (errors, arms) = program_errors(path, loaded, &|f| f == own_path);
        entries.extend(errors);
        warnings.extend(arms);
    }
    warnings.sort_by_key(|w| (w.file.clone(), w.warning.span.start));
    Ok(Report {
        entry_file: Some(own_path),
        entries,
        expansions,
        library,
        timings,
        warnings,
        sources,
        expanded,
        source_names,
    })
}

/// Whether `tauto run FILE` is how `path` runs: a Tauto file with statements
/// of its own to run (a top-level `let`, `perform`, …), not in a tote. A
/// library is checked as a program where a program imports it; a tote's file
/// runs with the tote, and `check --tote` checks it so.
fn runs_alone(path: &Path) -> bool {
    let Ok(source) = std::fs::read_to_string(path) else {
        return false;
    };
    lint_runs_alone(path, &source)
}

/// Like [`runs_alone`], with the file text already read: for `tauto lint`.
pub fn lint_runs_alone(path: &Path, source: &str) -> bool {
    if !crate::program::is_source_file(path) {
        return false;
    }
    let canonical = crate::program::canonical_path(path);
    if canonical
        .ancestors()
        .skip(1)
        .any(|dir| dir.join("Tauto.eure").is_file())
    {
        return false;
    }
    has_statements(source)
}

/// Whether `source` has statements of its own to run (a top-level `let`,
/// `perform`, …).
fn has_statements(source: &str) -> bool {
    crate::read::parse_program_unexpanded(source).is_ok_and(|p| {
        p.stmts.iter().any(|s| {
            matches!(
                s,
                Stmt::Let { .. }
                    | Stmt::Var { .. }
                    | Stmt::Assign { .. }
                    | Stmt::While { .. }
                    | Stmt::Expr(_)
            )
        })
    })
}

/// Whether `tauto run FILE` takes `path` as a program: a Tauto file with
/// statements of its own to run or a `main` function, in a tote or not.
fn is_program(path: &Path) -> bool {
    if !crate::program::is_source_file(path) {
        return false;
    }
    let Ok(source) = std::fs::read_to_string(path) else {
        return false;
    };
    crate::read::parse_program_unexpanded(&source).is_ok_and(|p| {
        p.stmts.iter().any(|s| match s {
            Stmt::Fn(f) => f.name.spelling() == Some("main"),
            Stmt::Let { .. }
            | Stmt::Var { .. }
            | Stmt::Assign { .. }
            | Stmt::While { .. }
            | Stmt::Expr(_) => true,
            _ => false,
        })
    })
}

/// Whether `m` is what extraction says when the only thing wrong is that
/// declarations use axioms (alone or joined with others of the same kind).
fn only_axiom_uses(m: &Message) -> bool {
    use tauto_message::Value;
    let inner = |name: &str| match m.get(name) {
        Some(Value::Message(inner)) => only_axiom_uses(inner),
        _ => false,
    };
    match m.id.as_ref() {
        "tauto-extract-uses-axioms" => true,
        "tauto-extract-located" => inner("what"),
        "tauto-extract-problems" => inner("first") && inner("rest"),
        _ => false,
    }
}

/// The tote `path` belongs to and the file its program starts from, when it
/// has one.
fn tote_program(path: &Path) -> Option<(PathBuf, Option<PathBuf>)> {
    if !crate::program::is_source_file(path) {
        return None;
    }
    let dir = path
        .ancestors()
        .skip(1)
        .find(|dir| dir.join("Tauto.eure").is_file())?;
    let main = crate::manifest::tote_entry(dir).filter(|p| p.is_file());
    Some((dir.to_path_buf(), main))
}

/// The Nib type, effect and use errors of `loaded`, the program `tauto run`
/// makes of `path`, at the place each is written, and the `match` arms of
/// the files `own` takes that no value reaches. A program that does not
/// extract (one that uses axioms, say) gives none: what `run` says about it
/// is not an error of its program.
///
/// A program that does not load is an error of the program: `tauto run` stops
/// at the same message, such as the type error of a `$` expression that a
/// macro expands.
fn program_errors(
    path: &Path,
    loaded: Result<crate::program::Loaded, Message>,
    own_file: &dyn Fn(&Path) -> bool,
) -> (Vec<FileEntry>, Vec<FileWarning>) {
    errors_of_program(path, loaded, own_file, false)
}

/// [`program_errors`]; with `missing_only`, only the effects a written row leaves out, which
/// the effects of a program read as written (not extracted) say all the same.
fn errors_of_program(
    path: &Path,
    loaded: Result<crate::program::Loaded, Message>,
    own_file: &dyn Fn(&Path) -> bool,
    missing_only: bool,
) -> (Vec<FileEntry>, Vec<FileWarning>) {
    let own = crate::program::canonical_path(path);
    let loaded = match loaded {
        Ok(loaded) => loaded,
        // What `tauto run` stops at when it loads is an error of the check
        // too: a check that skipped it would say ok of a file nothing read.
        Err(message) => {
            return (
                vec![FileEntry {
                    file: own,
                    entry: check::Entry {
                        name: "program".into(),
                        verdict: Verdict::Failed(Diagnostic::new(message, None)),
                    },
                }],
                Vec::new(),
            );
        }
    };
    let types = crate::types::check_program(&loaded.program_with_imports());
    // A program whose types do not check reports those errors only: the
    // effects and uses read after them report what follows from them (the
    // method of a class whose instance the types did not find, say).
    let rows = (!missing_only && types.errors.is_empty())
        .then(|| loaded.check_rows_with_types(crate::rows::Target::Rust, &types));
    let unused_effect_warnings: Vec<crate::deadcode::Warning> = rows
        .as_ref()
        .filter(|r| r.errors.is_empty())
        .map(|r| crate::unused_effects::analyze(&loaded.program, r))
        .unwrap_or_default();
    let errors: Vec<(
        tauto_message::Message,
        u32,
        Option<crate::rows::MissingEffect>,
    )> = if missing_only {
        loaded
            .check_rows_with_types(crate::rows::Target::Rust, &types)
            .errors
            .into_iter()
            .filter(|e| e.missing.is_some())
            .map(|e| (e.message.into(), e.span.start, e.missing))
            .collect()
    } else if !types.errors.is_empty() {
        types
            .errors
            .iter()
            .map(|e| (e.message.clone(), e.span.start, None))
            .collect()
    } else {
        let rows = rows.expect("rows checked when types succeed");
        if rows.errors.is_empty() {
            crate::exec::errors_before_run(&loaded.program, &rows)
                .into_iter()
                .map(|(m, at)| (m, at, None))
                .collect()
        } else {
            rows.errors
                .into_iter()
                .map(|e| (e.message.into(), e.span.start, e.missing))
                .collect()
        }
    };
    // The file and the place in it where `at` of the program is written.
    // Code that a macro or the standard library writes is placed where it is
    // written last in a file of the user's (the call of the macro), and
    // otherwise in the standard library's file that writes it, so that no
    // error is left without a place.
    let file_at = |at: u32| loaded.files.iter().rev().find(|f| f.base <= at);
    let place = |mut at: u32| {
        let on_disk = |at: u32| {
            file_at(at)
                .filter(|f| f.path.is_file())
                .map(|f| (crate::program::canonical_path(&f.path), at - f.base))
        };
        let mut last_on_disk = on_disk(at);
        while let Some((written, _)) = loaded.spans.origin(at) {
            at = written;
            last_on_disk = on_disk(at).or(last_on_disk);
        }
        on_disk(at).or(last_on_disk).or_else(|| {
            file_at(at)
                .filter(|f| f.path.starts_with(crate::stdlib::ROOT))
                .map(|f| (f.path.clone(), at - f.base))
        })
    };
    // Where an error is shown: the call of the macro whose expansion it is in, unless the
    // node was written in the same file as the call (a macro of the file itself).
    let error_place = |start: u32| {
        let mut at = start;
        let mut call = None;
        while let Some((written, expansion)) = loaded.spans.origin(at) {
            call = loaded
                .expansions
                .iter()
                .find(|e| e.id == expansion)
                .map(|e| e.call.start)
                .or(call);
            at = written;
        }
        if let Some(mut c) = call {
            while let Some((written, _)) = loaded.spans.origin(c) {
                c = written;
            }
            let call_file = file_at(c).filter(|f| f.path.is_file());
            if let Some(cf) = call_file
                && file_at(at).is_none_or(|f| f.base != cf.base)
            {
                return Some((crate::program::canonical_path(&cf.path), c - cf.base));
            }
        }
        place(start)
    };
    let mut arms: Vec<FileWarning> = types
        .redundant_arms
        .values()
        .filter_map(|span| {
            let (file, start) = place(span.start)?;
            own_file(&file).then(|| FileWarning {
                file,
                warning: crate::deadcode::Warning {
                    code: "unreachable_arm",
                    message: msg!("tauto-unreachable-arm"),
                    span: tauto_parol::Span::new(start, start + (span.end - span.start)),
                },
            })
        })
        .collect();
    arms.extend(loaded.import_warnings.iter().filter_map(|(message, span)| {
        let (file, start) = place(span.start)?;
        own_file(&file).then(|| FileWarning {
            file,
            warning: crate::deadcode::Warning {
                code: "unused_import_name",
                message: message.clone(),
                span: tauto_parol::Span::new(start, start + (span.end - span.start)),
            },
        })
    }));
    arms.extend(loaded.module_warnings.iter().filter_map(|(message, span)| {
        let (file, start) = place(span.start)?;
        own_file(&file).then(|| FileWarning {
            file,
            warning: crate::deadcode::Warning {
                code: "name_outer_not_imported",
                message: message.clone(),
                span: tauto_parol::Span::new(start, start + (span.end - span.start)),
            },
        })
    }));
    arms.extend(unused_effect_warnings.into_iter().filter_map(|warning| {
        let (file, start) = place(warning.span.start)?;
        let len = warning.span.end.saturating_sub(warning.span.start);
        own_file(&file).then(|| FileWarning {
            file,
            warning: crate::deadcode::Warning {
                code: warning.code,
                message: warning.message,
                span: tauto_parol::Span::new(start, start + len),
            },
        })
    }));
    arms.sort_by_key(|w| (w.file.clone(), w.warning.span.start));
    arms.dedup();
    let errors = errors
        .into_iter()
        .map(|(message, at, missing)| {
            let (file, span) = match error_place(at) {
                Some((file, at)) => (file, Some(tauto_parol::Span::new(at, at))),
                None => (own.clone(), None),
            };
            // An error in code a macro made says which macro made it, and where the
            // macro wrote the node, as a name error in an expansion does.
            let message = match loaded
                .files
                .iter()
                .find(|f| crate::program::canonical_path(&f.path) == file)
            {
                Some(f) => crate::read::expansion_notes(&loaded, f.base, at, message),
                None => message,
            };
            // The steps of a message that name places (`«byte N»`) are written as
            // `file:line:col`, as the place of the error itself is.
            let message = message.map_text(&|t| located_steps(&loaded, t));
            let mut diagnostic = Diagnostic::new(message, span);
            // The edit is made only where the row is written in the file, not by a macro.
            diagnostic.fix = missing
                .and_then(|m| missing_effect_fix(&loaded, &m))
                .filter(|(path, _)| crate::program::canonical_path(path) == file)
                .map(|(_, fix)| fix);
            FileEntry {
                file,
                entry: check::Entry {
                    name: "program".into(),
                    verdict: Verdict::Failed(diagnostic),
                },
            }
        })
        .collect();
    (errors, arms)
}

/// Each `«byte N»` of `text`, an offset into all the files of the program, as `file:line:col`.
fn located_steps(loaded: &crate::program::Loaded, text: &str) -> String {
    let mut out = String::new();
    let mut rest = text;
    while let Some((before, after)) = rest.split_once("«byte ") {
        out.push_str(before);
        let Some((offset, tail)) = after.split_once('»') else {
            out.push_str("«byte ");
            rest = after;
            continue;
        };
        match offset.parse().ok().and_then(|o| loaded.locate(o)) {
            Some((file, line, col)) => out.push_str(&format!("{}:{line}:{col}", file.display())),
            None => out.push_str("(unknown place)"),
        }
        rest = tail;
    }
    out.push_str(rest);
    out
}

/// The effects the functions of `path` perform and their written rows leave out, each with
/// the edit that writes it in, with the texts `source` gives, as an editor holds them. The
/// program is read as written, not extracted from a check as `tauto check` reads it: an editor
/// asks at every edit, and the effects of a function are the same either way.
pub fn missing_effects_with_source(
    path: &Path,
    source: &crate::program::Source<'_>,
) -> Vec<FileEntry> {
    let own = crate::program::canonical_path(path);
    let loaded = crate::program::load_with_source(path, source).map_err(|e| e.message);
    if loaded.is_err() {
        return Vec::new();
    }
    let (errors, _) = errors_of_program(path, loaded, &|f| f == own, true);
    errors.into_iter().filter(|e| e.file == own).collect()
}

/// The functions of `path` written `!?`, each as `tauto check` fails it: with the edit that
/// writes the row of its body in place of `!?` (the same one `tauto check --fix` makes), and
/// without it for a function whose row cannot be found. The texts `source` gives are those
/// an editor holds.
pub fn row_holes_with_source(
    path: &Path,
    source: &crate::program::Source<'_>,
) -> Vec<FileEntry> {
    let own = crate::program::canonical_path(path);
    let Ok(loaded) = crate::program::load_with_source(path, source) else {
        return Vec::new();
    };
    let mut out = Vec::new();
    crate::read::fail_row_holes(&mut out, &loaded);
    out.into_iter().filter(|e| e.file == own).collect()
}

/// The edit that writes the effect a function's row leaves out into the row, in the file where
/// the row is written (its path, and the span in it): none when a macro wrote the row.
pub fn missing_effect_fix(
    loaded: &crate::program::Loaded,
    m: &crate::rows::MissingEffect,
) -> Option<(PathBuf, check::Fix)> {
    if loaded.spans.origin(m.after).is_some() {
        return None;
    }
    let source = loaded.files.iter().rev().find(|f| f.base <= m.after)?;
    let stem = source.path.file_stem().map(|s| s.to_string_lossy());
    let fix = missing_effect_edit(&source.text, m.after - source.base, stem.as_deref(), m)?;
    Some((source.path.clone(), fix))
}

/// [`missing_effect_fix`] in the text of one file, the end of the result type at `after` in
/// it; `module` is the name the file's declarations are told apart by.
pub fn missing_effect_edit(
    text: &str,
    after: u32,
    module: Option<&str>,
    m: &crate::rows::MissingEffect,
) -> Option<check::Fix> {
    // An effect the file declares is written as the file names it, without the module, which
    // only tells it apart from one of the standard library.
    let effect = module
        .and_then(|module| m.effect.strip_prefix(&format!("{module}::")))
        .filter(|rest| !rest.contains("::"))
        .unwrap_or(&m.effect);
    let (at, text) = row_insertion(text, after as usize, effect)?;
    Some(check::Fix {
        title: format!("Write {effect} in the row"),
        span: tauto_parol::Span::new(at as u32, at as u32),
        text,
    })
}

/// Where and what to insert so that the row written after `after` in `text` (the end of a
/// function's result type) names `effect`: `! {a}` becomes `! {a, effect}`, `! {}` becomes
/// `! {effect}`, and a row variable alone, `! e`, becomes `! {effect} ∪ e`.
fn row_insertion(text: &str, after: usize, effect: &str) -> Option<(usize, String)> {
    let rest = text.get(after..)?;
    let bang = rest.len() - rest.trim_start().len();
    let rest = rest[bang..].strip_prefix('!')?;
    let row = after + bang + 1 + (rest.len() - rest.trim_start().len());
    let written = &text[row..];
    if !written.starts_with('{') {
        // A row variable, `! e`.
        return written
            .starts_with(tauto_parol::unicode::is_ident_start)
            .then(|| (row, format!("{{{effect}}} ∪ ")));
    }
    let mut depth = 0usize;
    for (i, c) in written.char_indices() {
        match c {
            '{' | '(' | '[' => depth += 1,
            '}' | ')' | ']' => {
                depth = depth.checked_sub(1)?;
                if depth == 0 {
                    let inner = &written[1..i];
                    let end = row + 1 + inner.trim_end().len();
                    return Some(if inner.trim().is_empty() {
                        (row + 1, effect.to_string())
                    } else {
                        (end, format!(", {effect}"))
                    });
                }
            }
            _ => {}
        }
    }
    None
}

/// What `tauto check --tote NAME` reports: the tote's own declarations, and of
/// the files it reads from its dependencies and the standard library, only
/// what did not check.
pub struct ToteReport {
    pub report: Report,
    /// The tote's own files, its `sources` and the rest, by canonical path.
    pub own: std::collections::BTreeSet<PathBuf>,
}

/// Directories `tauto check` should load when `path` is the positional
/// argument and `tote_flag` is whether `--tote` was written.
///
/// With `--tote`, `path` is a member `package.name` of the workspace that
/// contains the working directory. Without it, a workspace root checks every
/// member; any other directory is that single tote.
pub fn check_tote_dirs(path: &Path, tote_flag: bool) -> Result<Vec<PathBuf>, Message> {
    if tote_flag {
        let name = path.to_str().unwrap_or("");
        let cwd = std::env::current_dir().map_err(|e| {
            msg!(
                "tauto-workspace-cwd",
                error = e.to_string()
            )
        })?;
        return Ok(vec![crate::workspace::tote_flag_dir(&cwd, name)?]);
    }
    if !path.is_dir() {
        return Err(msg!(
            "tauto-workspace-not-directory",
            path = path.display().to_string()
        ));
    }
    let m = crate::manifest::read(path)?;
    if crate::workspace::is_workspace_root(&m) {
        return crate::workspace::member_dirs(path);
    }
    Ok(vec![path.to_path_buf()])
}

/// Checks each tote in `dirs` as [`check_tote_report`], merging reports in order.
pub fn check_totes_report(dirs: &[PathBuf]) -> Result<ToteReport, Message> {
    let mut combined: Option<ToteReport> = None;
    for dir in dirs {
        let next = check_tote_report(dir)?;
        combined = Some(match combined {
            None => next,
            Some(mut so_far) => {
                so_far.report.entries.extend(next.report.entries);
                so_far.own.extend(next.own);
                so_far
            }
        });
    }
    combined.ok_or_else(|| msg!("tauto-workspace-empty", root = ""))
}

/// Checks the tote in `dir` with its dependencies and what its files import:
/// its `sources` and every other Tauto file in it, such as proofs and examples.
/// A proof checked before with the same statement and dependencies is taken
/// from the proof cache, so a dependency is checked again only when it changes.
pub fn check_tote_report(dir: &Path) -> Result<ToteReport, Message> {
    // The tote is read for its inputs, for the kernel's check and for its program; each reading
    // goes on from what the one before expanded.
    let _kept = crate::program::KeepExpansions::on();
    let others = crate::program::package_other_files(dir)?;
    // Without other files the tote is checked from the files its program is read from, so
    // that the program below is extracted from this check instead of the kernel declaring
    // every file again.
    let tote_files = crate::program::tote_files(dir)?;
    let roots: Vec<PathBuf> = if others.is_empty() {
        tote_files.clone()
    } else {
        let mut roots: Vec<PathBuf> = crate::program::tote_inputs(dir)?
            .into_iter()
            .filter(|p| crate::program::is_source_file(p))
            .collect();
        roots.extend(others.iter().cloned());
        roots
    };
    // The tote's entry (`package.entry`, `src/main.taut` when not written) is the file whose
    // top level runs, however late it is read: the other files read after it are imported.
    let main = crate::manifest::tote_entry(dir).filter(|p| p.is_file());
    let mut input = {
        // The other files each import what they use: one is not given what another declares
        // unless it imports it, as when it is checked alone.
        let _alone = crate::program::StandaloneFiles::of(&others);
        crate::read::check_files_for_extraction(&roots, main.as_deref(), true, true)?
    };
    let all_checked = input
        .checked
        .entries
        .iter()
        .all(|e| !e.entry.failed() && !e.entry.incomplete());
    let program = (others.is_empty() && all_checked)
        .then(|| crate::extract::extract_program(&mut input, &tote_files));
    crate::phases::mark("extract");
    let mut loaded = input.loaded;
    loaded.per_file = input
        .sources
        .into_iter()
        .map(|(_, statements)| statements)
        .collect();
    let mut checked = input.checked;
    // The functions that only run were taken out before the kernel saw
    // them; they still get a line, so that what was not proved is not
    // mistaken for what was.
    let seen: BTreeSet<Name> = checked
        .entries
        .iter()
        .map(|e| e.entry.name.clone())
        .collect();
    for (file, stmts) in loaded.files.iter().zip(&loaded.per_file) {
        let mut fns = Vec::new();
        run_only_fns(stmts, &mut fns);
        for name in fns {
            if checked.runtime.contains(&name) && !seen.contains(&name) {
                checked.entries.push(FileEntry {
                    file: crate::program::canonical_path(&file.path),
                    entry: check::Entry {
                        name,
                        verdict: Verdict::Skipped(msg!("tauto-skipped-runs")),
                    },
                });
            }
        }
    }
    let sources = loaded
        .files
        .iter()
        .map(|f| (crate::program::canonical_path(&f.path), f.text.clone()))
        .collect();
    // A tote with a program runs as `run --tote` reads it, and is rejected
    // here for what that rejects.
    let own: BTreeSet<PathBuf> = crate::program::package_source_files(dir)?
        .iter()
        .chain(&others)
        .map(|p| crate::program::canonical_path(p))
        .collect();
    // A tote's files do not import, and what they declare is for one another.
    let mut warnings: Vec<FileWarning> = loaded
        .files
        .iter()
        .filter(|f| own.contains(&crate::program::canonical_path(&f.path)))
        .flat_map(|f| dead_code(&f.path, &f.text, false))
        .collect();
    for (f, stmts) in loaded.files.iter().zip(&loaded.per_file) {
        let file = crate::program::canonical_path(&f.path);
        // Ownership is which file's expanded stmts we walk (decls the tote
        // generated). Display may land in a dependency quote after origin.
        if !own.contains(&file) {
            continue;
        }
        merge_expanded_dead_code(&mut warnings, stmts, false, &loaded);
    }
    warnings.extend(unchecked_builtins(&loaded, &checked.runtime, &own));
    // A library, a tote without a program, is read as Nib all the same: a
    // function the kernel does not check (one written with `u64`) has its
    // types checked here, as when a program depends on the library.
    if checked
        .entries
        .iter()
        .all(|e| !e.entry.failed() && !e.entry.incomplete())
        && let Some(entry_main) = main.clone().or_else(|| own.iter().next().cloned())
    {
        // The program the tote gives fails here for what `tauto run` stops at when it loads.
        let (errors, arms) = program_errors(
            &entry_main,
            match program {
                Some(program) => program,
                None => crate::program::load_tote_in(dir),
            },
            &|f| own.contains(f),
        );
        checked.entries.extend(errors);
        warnings.extend(arms);
    }
    // Each command the tote gives runs as `tauto NAME` reads it in this tote,
    // and is rejected here for what that rejects.
    let manifest = crate::manifest::read(dir)?;
    for (name, command) in &manifest.commands {
        let main = crate::program::command_main(dir, &manifest, name, &command.main)?;
        if checked
            .entries
            .iter()
            .all(|e| !e.entry.failed() && !e.entry.incomplete())
        {
            let (errors, arms) = program_errors(
                &main,
                crate::program::load_command_in(dir, dir, name),
                &|f| own.contains(f),
            );
            checked.entries.extend(errors);
            warnings.extend(arms);
        }
    }
    warnings.sort_by_key(|w| (w.file.clone(), w.warning.span.start));
    let mut report = Report::from_parts(
        checked.entries,
        crate::check::expansion_infos(&loaded),
        sources,
    );
    report.warnings = warnings;
    Ok(ToteReport { report, own })
}

/// A function of the tote's own files that runs as written, and so leaves
/// the kernel's checking, only because it calls a built-in of the prelude
/// whose model the standard library declares, while the program reads that
/// model: a file imports `std::text`, but not this one. What a tote imports
/// from the standard library does not reach the totes that import it, so a
/// call such a function took for the model's `text_len` would otherwise
/// become the prelude's without a word. Said at the first such function of
/// each chain; those that use it say so in their own verdicts.
fn unchecked_builtins(
    loaded: &crate::program::Loaded,
    runtime: &std::collections::HashSet<Name>,
    own: &BTreeSet<PathBuf>,
) -> Vec<FileWarning> {
    let read: BTreeSet<&str> = loaded
        .files
        .iter()
        .filter(|f| crate::stdlib::text(&f.path).is_some())
        .filter_map(|f| f.path.file_stem()?.to_str())
        .collect();
    fn fns<'a>(stmts: &'a [Stmt], out: &mut Vec<&'a Stmt>) {
        for s in stmts {
            match s {
                Stmt::Fn(_) => out.push(s),
                Stmt::Mutual { items, .. } => fns(items, out),
                _ => {}
            }
        }
    }
    let mut out = Vec::new();
    for (i, (file, stmts)) in loaded.files.iter().zip(&loaded.per_file).enumerate() {
        let path = crate::program::canonical_path(&file.path);
        if !own.contains(&path) {
            continue;
        }
        // The standard library files this file itself imports: the builtin it
        // calls is its own choice when it imports the model.
        let imported: BTreeSet<&str> = loaded
            .imports
            .get(i)
            .into_iter()
            .flatten()
            .filter(|p| crate::stdlib::text(p).is_some())
            .filter_map(|p| p.file_stem()?.to_str())
            .collect();
        let mut these = Vec::new();
        fns(stmts, &mut these);
        for s in these {
            let Stmt::Fn(f) = s else { continue };
            if !runtime.contains(&f.name) {
                continue;
            }
            let mut refs: Vec<Name> = crate::lin::free_vars(&f.body).into_iter().collect();
            refs.sort();
            let found = refs.iter().find_map(|n| {
                if !crate::bindings::is_library(n, n.as_str()) || f.params.contains(n) {
                    return None;
                }
                let module = crate::stdlib::module_of(n)?;
                (read.contains(module) && !imported.contains(module)).then_some((n, module))
            });
            let Some((n, module)) = found else { continue };
            let Some(span) = check::stmt_span(loaded, i, s) else {
                continue;
            };
            out.push(FileWarning {
                file: path.clone(),
                warning: crate::deadcode::Warning {
                    code: "unchecked_builtin",
                    message: msg!(
                        "tauto-unchecked-builtin",
                        name = f.name.to_string(),
                        builtin = n.as_str(),
                        module = module
                    ),
                    span,
                },
            });
        }
    }
    out
}

fn run_only_fns(stmts: &[Stmt], out: &mut Vec<Name>) {
    for s in stmts {
        match s {
            Stmt::Fn(f) => out.push(f.name.clone()),
            Stmt::Mutual { items, .. } => run_only_fns(items, out),
            _ => {}
        }
    }
}

/// A status word padded with spaces to `width` display columns (wide
/// characters count two), so the names after it line up. The caller adds
/// one more space after the label.
fn label(word: String, width: usize) -> String {
    let w: usize = word.chars().map(|c| if c.is_ascii() { 1 } else { 2 }).sum();
    format!("{word}{}", " ".repeat(width.saturating_sub(w + 1)))
}

impl ToteReport {
    /// One line per declaration of the tote's own files, and per declaration
    /// elsewhere that failed or is incomplete (every one with `verbose`), then a
    /// line that counts them.
    pub fn text(&self, verbose: bool) -> String {
        let mut out = String::new();
        let (mut ok, mut failed, mut incomplete, mut skipped, mut hidden) = (0, 0, 0, 0, 0);
        for e in &self.report.entries {
            let own = self.own.contains(&e.file);
            match &e.entry.verdict {
                Verdict::Checked { .. } if own => ok += 1,
                // Not proof-checked, so never counted as ok.
                Verdict::Skipped(_) if own => skipped += 1,
                Verdict::Failed(_) => failed += 1,
                Verdict::Incomplete { .. } => incomplete += 1,
                _ => {}
            }
            let shown = verbose || own || e.entry.failed() || e.entry.incomplete();
            if !shown {
                hidden += 1;
                continue;
            }
            out.push_str(&self.report.entry_line(e));
        }
        out.push_str(&self.report.warning_lines());
        out.push_str(&format!(
            "{ok} ok, {failed} failed, {incomplete} incomplete"
        ));
        if skipped > 0 {
            out.push_str(&format!(", {skipped} skipped (not checked by the kernel)"));
        }
        if hidden > 0 {
            out.push_str(&format!(
                "; {hidden} declarations of dependencies and imports not shown (--verbose shows them)"
            ));
        }
        out.push('\n');
        out
    }
}

/// What kind of diagnostic this is, for a client to branch on.
fn code_of(d: &Diagnostic) -> &'static str {
    use crate::said::says;
    let m = &d.message;
    if d.detail.is_some() {
        "type_mismatch"
    } else if says(m, &["kernel-too-many-arguments"]) {
        "too_many_arguments"
    } else if says(m, CANNOT_INFER) {
        "cannot_infer"
    } else if says(m, crate::said::USES_FAILED) {
        "uses_failed_declaration"
    } else if says(m, crate::read::ALREADY_DEFINED) {
        "duplicate_declaration"
    } else if says(m, &["kernel-hole-twice", "totebag-state-index-twice"]) {
        "duplicate_hole"
    } else if says(m, &["kernel-let-unused"]) {
        "unused_binding"
    } else if says(m, &["kernel-core-rejects"]) {
        "core_rejects"
    } else {
        "error"
    }
}

const CANNOT_INFER: &[&str] = &[
    "kernel-core-cannot-infer-function",
    "kernel-cannot-infer-function",
    "kernel-hole-type-unknown",
    "kernel-implicit-no-match",
    "kernel-implicit-cannot-infer",
    "kernel-implicit-generic",
    "kernel-implicit-class-type",
    "kernel-implicit-instance-types",
];

impl Report {
    /// A report of verdicts checked elsewhere (an incremental checker's), with
    /// the text of every file they came from, by canonical path.
    pub fn from_parts(
        entries: Vec<FileEntry>,
        expansions: Vec<check::ExpansionInfo>,
        sources: BTreeMap<PathBuf, String>,
    ) -> Report {
        Report {
            entry_file: None,
            entries,
            expansions,
            library: Vec::new(),
            timings: Vec::new(),
            warnings: Vec::new(),
            sources,
            expanded: BTreeMap::new(),
            source_names: Default::default(),
        }
    }

    /// The original expanded declarations of a workspace revision, as kept
    /// before functions were set apart to run.
    pub fn with_loaded(mut self, entry: &Path, loaded: &crate::program::Loaded) -> Self {
        self.entry_file = Some(crate::program::canonical_path(entry));
        self.expanded = loaded
            .files
            .iter()
            .zip(&loaded.kernel_files)
            .filter(|(file, _)| !file.is_standard())
            .map(|(file, stmts)| {
                (
                    crate::program::canonical_path(&file.path),
                    (file.base, stmts.clone()),
                )
            })
            .collect();
        self.with_source_names(loaded.source_names())
    }

    pub fn with_source_names(
        mut self,
        names: BTreeMap<PathBuf, tauto_parse::source_names::SourceNames>,
    ) -> Self {
        self.source_names = names;
        self
    }

    pub fn source_name(&self, hole: &Hole, name: &Name) -> Result<String, Message> {
        let names = self
            .source_names
            .get(&hole.file)
            .ok_or_else(|| msg!("tauto-report-no-binding-environment"))?;
        let locals: Vec<Name> = hole
            .goal
            .context
            .iter()
            .map(|(name, _)| name.clone())
            .collect();
        Ok(names.name(name, &locals)?)
    }

    pub fn source_reference(&self, hole: &Hole, written: &str) -> Option<Name> {
        let names = self.source_names.get(&hole.file)?;
        let locals: Vec<_> = hole
            .goal
            .context
            .iter()
            .map(|(name, _)| name.clone())
            .collect();
        names.reference(written, &locals)
    }

    pub fn source_term(&self, hole: &Hole, term: &SurfaceTerm) -> Result<String, Message> {
        let names = self
            .source_names
            .get(&hole.file)
            .ok_or_else(|| msg!("tauto-report-no-binding-environment"))?;
        let locals: Vec<Name> = hole
            .goal
            .context
            .iter()
            .map(|(name, _)| name.clone())
            .collect();
        Ok(names.term(term, &locals)?)
    }

    /// The constants a proof may use, when the checker that made the verdicts
    /// knows them (`suggest`, `expand` and `library_json` read them).
    pub fn with_library(mut self, library: Vec<LibEntry>) -> Report {
        self.library = library;
        self
    }
}

/// Every file of the user's the check read, not only those that declare
/// something the kernel checks: a file that only declares an `extern` is
/// trusted too, and what is trusted is counted from these files. The
/// standard library is the trusted base and is not listed.
fn add_read_files(
    sources: &mut BTreeMap<PathBuf, String>,
    input: Option<&crate::read::ExtractionInput>,
) -> BTreeMap<PathBuf, (u32, Vec<Stmt>)> {
    let mut expanded = BTreeMap::new();
    for f in input.into_iter().flat_map(|i| &i.loaded.files) {
        if !f.is_standard() {
            sources
                .entry(crate::program::canonical_path(&f.path))
                .or_insert_with(|| f.text.clone());
        }
    }
    for (f, stmts) in input.into_iter().flat_map(|i| &i.sources) {
        if !f.is_standard() {
            expanded.insert(
                crate::program::canonical_path(&f.path),
                (f.base, stmts.clone()),
            );
        }
    }
    expanded
}

fn is_hypothesis(name: &str) -> bool {
    name.starts_with("ih'")
}

/// `line:col` (1-based, in characters) of a byte offset.
pub fn line_col(source: &str, offset: usize) -> (usize, usize) {
    let before = &source[..offset.min(source.len())];
    let line = before.matches('\n').count() + 1;
    let col = before.rsplit('\n').next().map_or(0, |l| l.chars().count()) + 1;
    (line, col)
}

impl Report {
    pub fn files(&self) -> impl Iterator<Item = (&Path, &str)> {
        self.sources.iter().map(|(p, t)| (p.as_path(), t.as_str()))
    }

    /// The statements of `file` as the check read them, macros expanded,
    /// when the check read it as one of the user's files.
    pub fn expanded(&self, file: &Path) -> Option<&[Stmt]> {
        self.expanded.get(file).map(|(_, s)| s.as_slice())
    }

    pub fn source(&self, file: &Path) -> &str {
        self.sources.get(file).map_or("", String::as_str)
    }

    /// The `extern` functions the files declare: signatures trusted as an
    /// axiom's statement is, listed with the axioms. One written in a
    /// `module`, a `mutual` or under an attribute is as trusted as one at the
    /// top, and a file that cannot be read is listed as such: what it trusts
    /// is not known, which is not the same as trusting nothing.
    pub fn externs(&self) -> Vec<String> {
        fn walk(stmts: &[crate::surface::Stmt], at: &dyn Fn(u32) -> String, out: &mut Vec<String>) {
            use crate::surface::Stmt;
            for stmt in stmts {
                match stmt {
                    Stmt::Extern { fns, types, .. } => {
                        out.extend(
                            types
                                .iter()
                                .map(|t| format!("extern type {} ({})", t.name, at(t.span.start))),
                        );
                        out.extend(
                            fns.iter()
                                .map(|f| format!("extern {} ({})", f.name, at(f.span.start))),
                        );
                    }
                    Stmt::Module { items, .. } | Stmt::Mutual { items, .. } => walk(items, at, out),
                    Stmt::Attributed { stmt, .. } => walk(std::slice::from_ref(stmt), at, out),
                    _ => {}
                }
            }
        }
        let mut out = Vec::new();
        for (path, source) in &self.sources {
            let at = |at: u32| {
                let line = source[..(at as usize).min(source.len())]
                    .matches('\n')
                    .count()
                    + 1;
                format!("{}:{line}", path.display())
            };
            if let Some((base, stmts)) = self.expanded.get(path) {
                walk(stmts, &|s| at(s.saturating_sub(*base)), &mut out);
                continue;
            }
            match crate::read::parse_program_unexpanded(source) {
                Ok(program) => walk(&program.stmts, &at, &mut out),
                Err(_) => out.push(format!("unread ({})", path.display())),
            }
        }
        out
    }

    pub fn status(&self) -> Status {
        if self.entries.iter().any(|e| e.entry.failed())
            || self
                .warnings
                .iter()
                .any(|w| crate::deadcode::is_error(w.warning.code))
        {
            Status::Failed
        } else if self.entries.iter().any(|e| e.entry.incomplete()) {
            Status::Incomplete
        } else {
            Status::Ok
        }
    }

    pub fn holes(&self) -> Vec<Hole> {
        let mut out = Vec::new();
        for e in &self.entries {
            if let Verdict::Incomplete { holes, .. } = &e.entry.verdict {
                for h in holes {
                    out.push(Hole {
                        file: e.file.clone(),
                        declaration: e.entry.name.to_string(),
                        goal: h.clone(),
                    });
                }
            }
        }
        out
    }

    pub fn place(&self, file: &Path, offset: usize) -> (usize, usize) {
        line_col(self.source(file), offset)
    }

    fn position(&self, file: &Path, span: Option<tauto_parol::Span>) -> Vec<(&'static str, Json)> {
        match span {
            Some(sp) => {
                let (line, col) = self.place(file, sp.start as usize);
                vec![("line", Json::Num(line)), ("col", Json::Num(col))]
            }
            None => Vec::new(),
        }
    }

    fn end_position(
        &self,
        file: &Path,
        span: Option<tauto_parol::Span>,
    ) -> Vec<(&'static str, Json)> {
        match span {
            Some(sp) => {
                let (line, col) = self.place(file, sp.end as usize);
                vec![("end_line", Json::Num(line)), ("end_col", Json::Num(col))]
            }
            None => Vec::new(),
        }
    }

    pub fn hole_json(&self, h: &Hole) -> Json {
        let mut fields = vec![
            ("name", s(&h.goal.name)),
            ("declaration", s(&h.declaration)),
            ("file", s(h.file.display().to_string())),
        ];
        fields.extend(self.position(&h.file, Some(h.goal.span)));
        fields.extend(self.end_position(&h.file, Some(h.goal.span)));
        typed(&mut fields, "goal", "goal_term", &h.goal.goal);
        if let Some(statement) = &h.goal.statement {
            typed(
                &mut fields,
                "declaration_type",
                "declaration_type_term",
                statement,
            );
        }
        fields.push((
            "context",
            Json::Arr(
                h.goal
                    .context
                    .iter()
                    .map(|(n, t)| {
                        // A hypothesis of an induction has a generated name
                        // (`ih'7`) that cannot be written: the proof reaches it
                        // by calling the theorem on the matched field.
                        let (kind, origin) = if is_hypothesis(n) {
                            ("induction_hypothesis", "induction_hypothesis")
                        } else if h.goal.params.contains(n) {
                            ("variable", "parameter")
                        } else {
                            ("variable", "local")
                        };
                        let mut f = vec![("name", s(n))];
                        typed(&mut f, "type", "type_term", t);
                        f.push(("kind", s(kind)));
                        f.push(("origin", s(origin)));
                        Json::Obj(f)
                    })
                    .collect(),
            ),
        ));
        // Unknowns of an implicit argument that nothing fixed: the goal is
        // not final until they are, and is never guessed.
        let mut metas: Vec<Name> = Vec::new();
        for t in std::iter::once(&h.goal.goal).chain(h.goal.context.iter().map(|(_, t)| t)) {
            for v in free_vars(t) {
                if v.starts_with('?') && !metas.contains(&v) {
                    metas.push(v);
                }
            }
        }
        fields.push(("unresolved_metas", Json::Arr(metas.iter().map(s).collect())));
        Json::Obj(fields)
    }

    /// The constants a proof may use, each with its type as text and as a
    /// tree. `file` is where a constant of the checked files was declared;
    /// the prelude's have none.
    pub fn library_json(&self) -> Json {
        let declared: BTreeMap<&str, &Path> = self
            .entries
            .iter()
            .map(|e| (e.entry.name.as_str(), e.file.as_path()))
            .collect();
        Json::Arr(
            self.library
                .iter()
                .map(|l| {
                    let mut f = vec![("name", s(&l.name)), ("kind", s(l.kind))];
                    typed(&mut f, "type", "type_term", &l.ty);
                    f.push(("implicit", Json::Num(l.implicit)));
                    f.push(("state", s(l.state)));
                    if let Some(file) = declared.get(l.name.as_str()) {
                        f.push(("file", s(file.display().to_string())));
                    }
                    Json::Obj(f)
                })
                .collect(),
        )
    }

    /// The whole answer as JSON: the status, each declaration's verdict, the
    /// goals of the holes and the errors.
    pub fn json(&self) -> Json {
        let mut declarations = Vec::new();
        let mut errors = Vec::new();
        for e in &self.entries {
            let file = e.file.display().to_string();
            let mut fields = vec![("name", s(&e.entry.name)), ("file", s(&file))];
            match &e.entry.verdict {
                Verdict::Checked { axioms } => {
                    fields.push(("status", s("ok")));
                    fields.push(("axioms", Json::Arr(axioms.iter().map(s).collect())));
                }
                Verdict::Skipped(why) => {
                    fields.push(("status", s("skipped")));
                    fields.push(("reason", s(why)));
                }
                Verdict::Failed(d) => {
                    fields.push(("status", s("failed")));
                    errors.push(self.error_json(&e.entry.name, &e.file, d));
                }
                Verdict::Incomplete { holes, uses } => {
                    fields.push(("status", s("incomplete")));
                    fields.push((
                        "holes",
                        Json::Arr(holes.iter().map(|h| s(&h.name)).collect()),
                    ));
                    fields.push(("uses_incomplete", Json::Arr(uses.iter().map(s).collect())));
                }
            }
            declarations.push(Json::Obj(fields));
        }
        Json::Obj(vec![
            ("status", s(self.status().name())),
            ("declarations", Json::Arr(declarations)),
            ("externs", Json::Arr(self.externs().iter().map(s).collect())),
            (
                "holes",
                Json::Arr(self.holes().iter().map(|h| self.hole_json(h)).collect()),
            ),
            ("errors", Json::Arr(errors)),
            ("warnings", Json::Arr(self.warnings_json())),
            ("expansions", Json::Arr(self.expansions_json())),
        ])
    }

    fn expansions_json(&self) -> Vec<Json> {
        self.expansions
            .iter()
            .map(|e| {
                let mut f = vec![
                    ("id", Json::Num(e.id as usize)),
                    ("macro", s(&e.macro_name)),
                    ("kind", s(e.kind)),
                ];
                if let Some(p) = e.parent {
                    f.push(("parent", Json::Num(p as usize)));
                }
                if let Some((file, line, col)) = &e.at {
                    f.push(("file", s(file.display().to_string())));
                    f.push(("line", Json::Num(*line)));
                    f.push(("col", Json::Num(*col)));
                }
                f.push(("steps", Json::Num(e.steps as usize)));
                f.push(("captures", Json::Arr(e.captures.iter().map(s).collect())));
                Json::Obj(f)
            })
            .collect()
    }

    fn error_json(&self, declaration: &str, file: &Path, d: &Diagnostic) -> Json {
        let mut fields = vec![
            ("declaration", s(declaration)),
            ("file", s(file.display().to_string())),
        ];
        fields.extend(self.position(file, d.span));
        fields.extend(self.end_position(file, d.span));
        fields.push(("code", s(code_of(d))));
        fields.push(("message", s(d.message.to_string())));
        if let Some(m) = &d.detail {
            typed(&mut fields, "expected", "expected_term", &m.expected);
            typed(&mut fields, "found", "found_term", &m.found);
            if let Some((e, f)) = &m.differing {
                let mut part = vec![
                    ("expected", s(describe(e))),
                    ("expected_term", term_json(e)),
                    ("found", s(describe(f))),
                    ("found_term", term_json(f)),
                ];
                if let Some(sp) = m.differing_span {
                    part.extend(self.position(file, Some(sp)));
                    part.extend(self.end_position(file, Some(sp)));
                }
                fields.push(("differing", Json::Obj(part)));
            }
            if let Some((callee, index)) = &m.argument {
                fields.push((
                    "argument",
                    Json::Obj(vec![("callee", s(callee)), ("index", Json::Num(*index))]),
                ));
            }
        }
        if let Some(fix) = &d.fix {
            let mut edit = vec![("title", s(&fix.title))];
            edit.extend(self.position(file, Some(fix.span)));
            edit.extend(self.end_position(file, Some(fix.span)));
            edit.push(("text", s(&fix.text)));
            fields.push(("fix", Json::Obj(edit)));
        }
        Json::Obj(fields)
    }

    /// The declarations that took longest, slowest first, with the time
    /// of all of them (`tauto check --timings`).
    pub fn text_timings(&self, shown: usize) -> String {
        let mut slow: Vec<&check::Timing> = self.timings.iter().collect();
        slow.sort_by(|a, b| b.elapsed.cmp(&a.elapsed));
        let total: std::time::Duration = self.timings.iter().map(|t| t.elapsed).sum();
        let cached = self.timings.iter().filter(|t| t.cached).count();
        let mut out = format!(
            "timings: {} declarations, {:.3}s in all",
            self.timings.len(),
            total.as_secs_f64()
        );
        if cached > 0 {
            // A proof from the cache was not checked again: its time is not
            // what checking it takes (`--fresh` checks every proof).
            out.push_str(&format!(
                "; {cached} proofs from the cache, not checked again (--fresh checks them)"
            ));
        }
        out.push_str("; the slowest:\n");
        for t in slow.into_iter().take(shown) {
            out.push_str(&format!(
                "{:>9.3}s {:>12} steps  {}",
                t.elapsed.as_secs_f64(),
                t.steps,
                t.name
            ));
            if t.cached {
                out.push_str("  (cached)");
            }
            if !t.top.is_empty() {
                let top: Vec<String> = t.top.iter().map(|(n, k)| format!("{n} ×{k}")).collect();
                out.push_str(&format!("  (unfolded most: {})", top.join(", ")));
            }
            out.push('\n');
        }
        out
    }

    /// `--timings=json`: every declaration, in order.
    pub fn timings_json(&self) -> Json {
        Json::Arr(
            self.timings
                .iter()
                .map(|t| {
                    Json::Obj(vec![
                        ("name", s(t.name.clone())),
                        ("micros", Json::Num(t.elapsed.as_micros() as usize)),
                        ("steps", Json::Num(t.steps as usize)),
                        ("cached", Json::Bool(t.cached)),
                        (
                            "unfolded_most",
                            Json::Arr(
                                t.top
                                    .iter()
                                    .map(|(n, k)| {
                                        Json::Obj(vec![
                                            ("name", s(n.clone())),
                                            ("times", Json::Num(*k as usize)),
                                        ])
                                    })
                                    .collect(),
                            ),
                        ),
                    ])
                })
                .collect(),
        )
    }

    /// The same answer for a person: one line per declaration with its
    /// verdict, then one `trusted` line per `extern`. The declarations an
    /// imported file has that the kernel does not check (a macro's helpers)
    /// are one line per file, with how many; `--json` lists each.
    pub fn text(&self) -> String {
        let mut out = String::new();
        let entry = self
            .entry_file
            .as_ref()
            .or_else(|| self.entries.last().map(|e| &e.file));
        let mut skipped: Vec<(&Path, usize)> = Vec::new();
        for e in &self.entries {
            if matches!(e.entry.verdict, Verdict::Skipped(_)) && Some(&e.file) != entry {
                match skipped.iter_mut().find(|(f, _)| *f == e.file.as_path()) {
                    Some((_, n)) => *n += 1,
                    None => skipped.push((&e.file, 1)),
                }
            }
        }
        for (f, n) in &skipped {
            out.push_str(&format!(
                "skipped {n} of {} (not checked by the kernel; --json lists them)\n",
                f.display()
            ));
        }
        for e in &self.entries {
            if matches!(e.entry.verdict, Verdict::Skipped(_)) && Some(&e.file) != entry {
                continue;
            }
            out.push_str(&self.entry_line(e));
        }
        for e in self.externs() {
            out.push_str(&format!("{} {e}\n", msg!("tauto-label-trusted")));
        }
        out.push_str(&self.warning_lines());
        out
    }

    /// The answer for a person checking `own`: only what went wrong in that
    /// file, then one summary line with the counts and the axioms used.
    /// Declarations of imported files are counted, not listed; so are the
    /// skipped ones. A failure that only uses another declaration that
    /// failed is counted under that one.
    pub fn summary_text(&self, own: &Path) -> String {
        let own = crate::program::canonicalize(own).unwrap_or_else(|_| own.to_path_buf());
        let mut out = String::new();
        let (mut ok, mut failed, mut incomplete, mut skipped, mut imported) = (0, 0, 0, 0, 0);
        let mut cascaded = 0;
        let mut axioms = BTreeSet::new();
        for e in &self.entries {
            if e.file != own {
                imported += 1;
                if e.entry.failed() || e.entry.incomplete() {
                    // A problem outside the file still has to be seen.
                    out.push_str(&self.entry_line(e));
                }
                continue;
            }
            match &e.entry.verdict {
                Verdict::Checked { axioms: a } => {
                    ok += 1;
                    axioms.extend(a.iter().cloned());
                }
                Verdict::Skipped(_) => skipped += 1,
                Verdict::Failed(d)
                    if crate::said::ends_with(&d.message, &["kernel-uses-failed"]).is_some() =>
                {
                    failed += 1;
                    cascaded += 1;
                }
                Verdict::Failed(_) => {
                    failed += 1;
                    out.push_str(&self.entry_line(e));
                }
                Verdict::Incomplete { .. } => {
                    incomplete += 1;
                    out.push_str(&self.entry_line(e));
                }
            }
        }
        for e in self.externs() {
            out.push_str(&format!("{} {e}\n", msg!("tauto-label-trusted")));
        }
        out.push_str(&self.warning_lines());
        // Counts go in as strings so no locale groups their digits.
        let n = |n: usize| n.to_string();
        let (ok, failed, incomplete) = (n(ok), n(failed), n(incomplete));
        let mut line = msg!(
            "tauto-summary-counts",
            ok = ok.as_str(),
            failed = failed.as_str(),
            incomplete = incomplete.as_str()
        )
        .to_string();
        if cascaded > 0 {
            let count = n(cascaded);
            line.push_str(&format!(
                " {}",
                msg!("tauto-summary-cascaded", count = count.as_str())
            ));
        }
        let (skipped, imported) = (n(skipped), n(imported));
        line.push_str(
            &msg!(
                "tauto-summary-skipped",
                skipped = skipped.as_str(),
                imported = imported.as_str()
            )
            .to_string(),
        );
        if !self.warnings.is_empty() {
            let count = n(self.warnings.len());
            line.push_str(&msg!("tauto-summary-warnings", count = count.as_str()).to_string());
        }
        if axioms.is_empty() {
            line.push_str(&msg!("tauto-summary-axioms-none").to_string());
        } else {
            let axioms: Vec<_> = axioms.into_iter().collect();
            let list = axioms
                .iter()
                .map(Name::as_str)
                .collect::<Vec<_>>()
                .join(", ");
            line.push_str(&msg!("tauto-summary-axioms", list = list.as_str()).to_string());
        }
        out.push_str(&line);
        out.push('\n');
        out
    }

    /// What `tauto check` shows a person: each declaration that failed, each
    /// hole and each use of an incomplete declaration, then each warning, in
    /// the order of the report. A failure that only uses another declaration
    /// that failed is left out when another failure is shown, since that one
    /// says what to fix.
    pub fn problems(&self) -> Vec<Problem<'_>> {
        let cascades =
            |d: &Diagnostic| crate::said::ends_with(&d.message, &["kernel-uses-failed"]).is_some();
        let root_shown = self.entries.iter().any(|e| match &e.entry.verdict {
            Verdict::Failed(d) => !cascades(d),
            _ => false,
        });
        let mut out = Vec::new();
        for e in &self.entries {
            let name = crate::surface::qualify::written(&e.entry.name);
            let source = self.source(&e.file);
            match &e.entry.verdict {
                Verdict::Failed(d) if root_shown && cascades(d) => {}
                Verdict::Failed(d) => {
                    // The whole program's errors belong to no declaration.
                    let label = if e.entry.name.as_str() == "program" {
                        String::new()
                    } else {
                        format!("in `{name}`")
                    };
                    for d in std::iter::once(d).chain(&d.also) {
                        out.push(Problem {
                            severity: "error".into(),
                            code: match d.message.as_text() {
                                Some(_) => String::new(),
                                None => d.message.id.to_string(),
                            },
                            file: &e.file,
                            source,
                            span: d.span,
                            message: d.message.to_string(),
                            label: label.clone(),
                            notes: d
                                .fix
                                .iter()
                                .map(|f| format!("help: {}", f.title))
                                .chain(d.help.iter().map(|h| format!("help: {h}")))
                                .collect(),
                        });
                    }
                }
                Verdict::Incomplete { holes, uses } => {
                    for h in holes {
                        out.push(Problem {
                            severity: "incomplete".into(),
                            code: "hole".into(),
                            file: &e.file,
                            source,
                            span: Some(h.span),
                            message: msg!(
                                "tauto-hole-not-written",
                                hole = h.name.to_string(),
                                name = name.to_string()
                            )
                            .to_string(),
                            label: String::new(),
                            notes: vec![format!("goal: ⊢ {}", describe(&h.goal))],
                        });
                    }
                    for u in uses {
                        out.push(Problem {
                            severity: "incomplete".into(),
                            code: "uses-incomplete".into(),
                            file: &e.file,
                            source,
                            span: None,
                            message: msg!(
                                "tauto-uses-incomplete",
                                name = name.to_string(),
                                used = u.to_string()
                            )
                            .to_string(),
                            label: String::new(),
                            notes: Vec::new(),
                        });
                    }
                }
                Verdict::Checked { .. } | Verdict::Skipped(_) => {}
            }
        }
        for w in &self.warnings {
            let severity = if crate::deadcode::is_error(w.warning.code) {
                format!("error[{}]", w.warning.code)
            } else {
                format!("warning[{}]", w.warning.code)
            };
            out.push(Problem {
                severity,
                code: w.warning.code.to_string(),
                file: &w.file,
                source: self.source(&w.file),
                span: Some(w.warning.span),
                message: w.warning.message.to_string(),
                label: String::new(),
                notes: Vec::new(),
            });
        }
        out
    }

    /// One line per warning: `warning CODE: FILE:LINE:COL: message`.
    pub fn warning_lines(&self) -> String {
        let mut out = String::new();
        for w in &self.warnings {
            let (l, c) = self.place(&w.file, w.warning.span.start as usize);
            out.push_str(&format!(
                "warning {}: {}:{l}:{c}: {}\n",
                w.warning.code,
                w.file.display(),
                w.warning.message
            ));
        }
        out
    }

    fn warnings_json(&self) -> Vec<Json> {
        self.warnings
            .iter()
            .map(|w| {
                let mut fields = vec![("file", s(w.file.display().to_string()))];
                fields.extend(self.position(&w.file, Some(w.warning.span)));
                fields.extend(self.end_position(&w.file, Some(w.warning.span)));
                fields.push(("code", s(w.warning.code)));
                fields.push(("message", s(&w.warning.message)));
                Json::Obj(fields)
            })
            .collect()
    }

    fn entry_line(&self, e: &FileEntry) -> String {
        let mut out = String::new();
        let file = e.file.display().to_string();
        let name = crate::surface::qualify::written(&e.entry.name);
        match &e.entry.verdict {
            Verdict::Checked { axioms } if axioms.is_empty() => {
                out.push_str(&format!(
                    "{} {name}\n",
                    label(msg!("tauto-label-ok").to_string(), 8)
                ));
            }
            Verdict::Checked { axioms } => {
                let list = axioms
                    .iter()
                    .map(Name::as_str)
                    .collect::<Vec<_>>()
                    .join(", ");
                out.push_str(&format!(
                    "{} {} {}\n",
                    label(msg!("tauto-label-ok").to_string(), 8),
                    name,
                    msg!("tauto-entry-axioms", list = list.as_str())
                ))
            }
            Verdict::Skipped(why) => {
                out.push_str(&format!(
                    "{} {name} ({why})\n",
                    label(msg!("tauto-label-skipped").to_string(), 8)
                ));
            }
            Verdict::Failed(d) => {
                let place = match d.span {
                    Some(sp) => {
                        let (l, c) = self.place(&e.file, sp.start as usize);
                        format!("{file}:{l}:{c}: ")
                    }
                    None => format!("{file}: "),
                };
                out.push_str(&format!(
                    "{} {}: {place}{}\n",
                    label(msg!("tauto-label-failed").to_string(), 8),
                    name,
                    d.message
                ));
            }
            Verdict::Incomplete { holes, uses } => {
                let mut why: Vec<String> = holes.iter().map(|h| format!("?{}", h.name)).collect();
                why.extend(uses.iter().map(|u| {
                    let u = u.to_string();
                    msg!("tauto-entry-uses", name = u.as_str()).to_string()
                }));
                out.push_str(&format!(
                    "{} {} ({})\n",
                    label(msg!("tauto-label-incomplete").to_string(), 0),
                    name,
                    why.join(", ")
                ));
            }
        }
        out
    }

    /// One goal, as a proof state: the variables in scope, then `⊢ goal`.
    pub fn goal_text(&self, h: &Hole) -> String {
        let (line, col) = self.place(&h.file, h.goal.span.start as usize);
        let mut out = format!(
            "?{} in {} ({}:{line}:{col})\n",
            h.goal.name,
            h.declaration,
            h.file.display()
        );
        for (n, t) in &h.goal.context {
            if is_hypothesis(n) {
                out.push_str(&format!(
                    "  (induction hypothesis, by a call on the matched field) : {}\n",
                    describe(t)
                ));
            } else {
                out.push_str(&format!("  {n} : {}\n", describe(t)));
            }
        }
        out.push_str(&format!("⊢ {}\n", describe(&h.goal.goal)));
        out
    }
}

/// The hole named `name` in `path` itself (not in a file it imports).
pub fn find_hole(report: &Report, path: &Path, name: &str) -> Result<Hole, Message> {
    // As the loader names files, so that a file only an editor holds (not on
    // disk) is found too.
    let root = crate::program::canonical_path(path);
    let mut found = report
        .holes()
        .into_iter()
        .filter(|h| h.goal.name == name && h.file == root);
    let Some(hole) = found.next() else {
        return Err(msg!(
            "tauto-no-hole",
            name = name,
            path = path.display().to_string()
        ));
    };
    if found.next().is_some() {
        return Err(msg!(
            "tauto-hole-many",
            name = name,
            path = path.display().to_string()
        ));
    }
    Ok(hole)
}

/// A candidate for a hole, checked but not written.
pub struct Attempt {
    pub hole: Hole,
    pub candidate: String,
    pub report: Report,
    pub before: Vec<Hole>,
    /// The declaration with the hole is not rejected by the candidate.
    pub accepted: bool,
}

/// The text of the file `hole` is in with `expr` in place of the hole, spliced
/// as written.
pub fn splice(report: &Report, hole: &Hole, expr: &str) -> Result<String, Message> {
    let name = &hole.goal.name;
    if name.starts_with("law:") {
        return splice_law(report, hole, expr);
    }
    let source = report.source(&hole.file);
    let (start, end) = (hole.goal.span.start as usize, hole.goal.span.end as usize);
    if source.get(start..end) != Some(&format!("?{name}")) {
        return Err(msg!("tauto-hole-text-differs", name = name.as_str()));
    }
    Ok(format!("{}{}{}", &source[..start], expr, &source[end..]))
}

/// The declarations of `source`, the items of a `mutual` block among them.
fn declarations(source: &str) -> Vec<Stmt> {
    let Ok(program) = tauto_parse::parse_program_unresolved_at(source, 0) else {
        return Vec::new();
    };
    let mut out = Vec::new();
    for s in program.stmts {
        match s {
            Stmt::Mutual { items, .. } => out.extend(items),
            s => out.push(s),
        }
    }
    out
}

fn rename_ident(text: &str, from: &str, to: &str) -> String {
    let word = tauto_parol::unicode::is_ident_continue;
    let mut out = String::new();
    let mut rest = text;
    while let Some(i) = rest.find(from) {
        let before = rest[..i].chars().next_back();
        let after = rest[i + from.len()..].chars().next();
        out.push_str(&rest[..i]);
        if before.is_some_and(word) || after.is_some_and(word) {
            out.push_str(from);
        } else {
            out.push_str(to);
        }
        rest = &rest[i + from.len()..];
    }
    out.push_str(rest);
    out
}

/// `?law:C(H)::l`: the law `l` of the instance `C(H)` that is not proved.
/// `expr` is its proof: the law is written into the instance, with the
/// statement of the class and `H` for its parameter (or, for a law written
/// without a body, the body is added).
fn splice_law(report: &Report, hole: &Hole, expr: &str) -> Result<String, Message> {
    let name = &hole.goal.name;
    let source = report.source(&hole.file);
    let (start, end) = (hole.goal.span.start as usize, hole.goal.span.end as usize);
    let at = source
        .get(start..end)
        .ok_or_else(|| msg!("tauto-hole-text-missing", name = name.as_str()).to_string())?;
    let law = name.rsplit("::").next().unwrap_or_default();
    let class = name
        .trim_start_matches("law:")
        .split('(')
        .next()
        .unwrap_or_default();
    if at.starts_with("theorem") {
        return Ok(format!("{} {{ {expr} }}{}", &source[..end], &source[end..]));
    }
    let instance = declarations(source)
        .into_iter()
        .find_map(|s| match s {
            Stmt::Instance(i)
                if i.span.start as usize == start && i.class.spelling() == Some(class) =>
            {
                Some(i)
            }
            _ => None,
        })
        .ok_or_else(|| {
            msg!(
                "tauto-hole-no-instance",
                class = class,
                name = name.as_str()
            )
            .to_string()
        })?;
    let (decl, decl_source) = report
        .files()
        .find_map(|(_, text)| {
            declarations(text).into_iter().find_map(|s| match s {
                Stmt::Class(c) if c.name.spelling() == Some(class) => Some((c, text.to_string())),
                _ => None,
            })
        })
        .ok_or_else(|| msg!("tauto-hole-no-class", class = class).to_string())?;
    let law_decl = decl
        .laws
        .iter()
        .find(|l| l.name.spelling() == Some(law))
        .ok_or_else(|| msg!("tauto-hole-no-law", class = class, law = law).to_string())?;
    let header = decl_source
        .get(law_decl.span.start as usize..law_decl.span.end as usize)
        .ok_or_else(|| msg!("tauto-hole-law-text", law = law, class = class).to_string())?;
    let item = rename_ident(header.trim(), &decl.param, &describe(&instance.head));
    let close = source[..instance.span.end as usize]
        .rfind('}')
        .ok_or_else(|| msg!("tauto-hole-no-brace", name = name.as_str()).to_string())?;
    let body = source[..close].trim_end().len();
    Ok(format!(
        "{}\n  {item} {{ {expr} }}\n{}",
        &source[..body],
        &source[close..]
    ))
}

/// Puts `expr` in place of `?name` in `path` and checks the result, leaving
/// the file as it is. The text of `expr` is spliced as written, so it is a
/// term that reads as one wherever the hole stands (a call, a name, a
/// `{ … }` block).
pub fn try_fill(path: &Path, name: &str, expr: &str) -> Result<Attempt, Message> {
    let before = check_report(path, None)?;
    let hole = find_hole(&before, path, name)?;
    let candidate = splice(&before, &hole, expr)?;
    let report = check_report(path, Some(&candidate))
        .map_err(|e| msg!("tauto-fill-breaks", expr = expr, name = name, error = e))?;
    // Macro failures, including proof steps, are reported separately from
    // declarations in the file containing the call.
    let macro_failures = |r: &Report| {
        r.entries
            .iter()
            .filter(|e| {
                e.entry.name.spelling() == Some("macro") && e.file == hole.file && e.entry.failed()
            })
            .count()
    };
    let accepted = !report
        .entries
        .iter()
        .any(|e| e.entry.name.as_str() == hole.declaration && e.entry.failed())
        && macro_failures(&report) <= macro_failures(&before);
    let before_holes: Vec<Hole> = before
        .holes()
        .into_iter()
        .filter(|h| h.file == hole.file)
        .collect();
    Ok(Attempt {
        hole,
        candidate,
        report,
        before: before_holes,
        accepted,
    })
}

impl Attempt {
    pub fn json(&self) -> Json {
        let Json::Obj(mut fields) = self.report.json() else {
            unreachable!("a report is an object")
        };
        // Holes keep their names, so an editor can follow them: the ones this
        // candidate closed, and the ones it made.
        let before: Vec<String> = self.before.iter().map(|h| h.goal.name.clone()).collect();
        let after: Vec<String> = self
            .report
            .holes()
            .iter()
            .filter(|h| h.file == self.hole.file)
            .map(|h| h.goal.name.clone())
            .collect();
        let names = |v: Vec<&String>| Json::Arr(v.into_iter().map(s).collect());
        let mut out = vec![
            ("hole", s(&self.hole.goal.name)),
            ("accepted", Json::Bool(self.accepted)),
            (
                "closed_holes",
                names(before.iter().filter(|n| !after.contains(n)).collect()),
            ),
            (
                "new_holes",
                names(after.iter().filter(|n| !before.contains(n)).collect()),
            ),
        ];
        out.append(&mut fields);
        Json::Obj(out)
    }
}
