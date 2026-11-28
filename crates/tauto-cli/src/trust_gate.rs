//! The user approves what a run is trusted with before it runs, and again
//! whenever that changes: the `trust` section of the project's `Tauto.eure`,
//! `trust.run` (the paths and hosts `tauto run` is narrowed to) among it.
//!
//! What was approved last is kept as a snapshot under `~/.tauto/approved/`
//! (or `$TAUTO_HOME/approved/`), one file per project folder, named by a
//! hash of its absolute path. When what is written now
//! differs from the snapshot, or there is no snapshot yet, the whole of what
//! would be trusted is shown with the lines that changed marked, and the
//! user is asked at the terminal; the answer is No unless it is `y` or
//! `yes`. Without a terminal the run does not start, as a run's question at
//! its start without one is not run; `--approve-trust` approves without asking,
//! for scripts and CI that have reviewed the files themselves.
//!
//! A snapshot is of what the run would be trusted with, not of the file's
//! bytes: a comment or a reordering that grants nothing new asks nothing.
//! Every key of `trust` is shown and compared, so a key added later is
//! covered without a change here. A key wider than the formatter's width is
//! broken onto several lines when it is shown, one field of a record (or one
//! item of a list) a line; the line that is saved and compared stays flat, so
//! the break changes no grant.

use std::path::{Path, PathBuf};

use eure_document::document::EureDocument;
use eure_document::document::node::NodeValue;
use eure_document::value::PrimitiveValue as P;

/// One thing to approve: where it is written, and what it trusts, one grant
/// per line.
struct Source {
    title: String,
    path: PathBuf,
    lines: Vec<String>,
}

/// Asks for whatever the run is trusted with that was not approved before.
/// `args` are the command's arguments, its name first; `--approve-trust` is
/// taken out of them. `Err` is the message of a run that must not start.
pub(crate) fn check(args: &mut Vec<String>) -> Result<(), String> {
    let approve = take_approve(args);
    approve_sources(sources(args)?, approve)
}

/// `tauto NAME` for a command of the project in `dir`, whose `Tauto.eure`
/// reads `text`: its `trust` section is approved as for `tauto run`, from
/// the same text the command is then granted from.
pub(crate) fn check_project(dir: &Path, text: &str, approve: bool) -> Result<(), String> {
    approve_sources(vec![project_source(dir, text)?], approve)
}

/// Whether `--approve-trust` is among tauto's own arguments (before `--`),
/// taking it out of them.
pub(crate) fn take_approve(args: &mut Vec<String>) -> bool {
    let end = args.iter().position(|a| a == "--").unwrap_or(args.len());
    let approve = args[..end].iter().any(|a| a == "--approve-trust");
    if approve {
        let mut i = 0;
        args.retain(|a| {
            i += 1;
            !(i <= end && a == "--approve-trust")
        });
    }
    approve
}

fn approve_sources(sources: Vec<Source>, approve: bool) -> Result<(), String> {
    let pending: Vec<(Source, Option<Vec<String>>)> = sources
        .into_iter()
        .filter_map(|s| {
            let before = load(&s.path);
            (before.as_ref() != Some(&s.lines) && !(before.is_none() && s.lines.is_empty()))
                .then_some((s, before))
        })
        .collect();
    if pending.is_empty() {
        return Ok(());
    }
    let shown = describe(&pending);
    if !approve {
        let question = format!("{shown}{} ", crate::i18n::t!("trust-gate-question"));
        let Some(answer) = tauto_rt::permissions::ask_terminal(&question) else {
            return Err(format!(
                "{shown}{}",
                crate::i18n::t!("trust-gate-no-terminal")
            ));
        };
        if !matches!(answer.trim().to_ascii_lowercase().as_str(), "y" | "yes") {
            return Err(crate::i18n::t!("trust-gate-not-approved"));
        }
    }
    for (s, _) in &pending {
        save(&s.path, &s.lines)?;
    }
    Ok(())
}

/// The whole of what each source trusts, with `+` before a line that is new
/// since the last approval and `-` before one that is gone.
fn describe(pending: &[(Source, Option<Vec<String>>)]) -> String {
    let mut out = String::new();
    for (s, before) in pending {
        match before {
            None => out.push_str(&crate::i18n::t!("trust-gate-new", title = &s.title)),
            Some(_) => out.push_str(&crate::i18n::t!("trust-gate-changed", title = &s.title)),
        }
        out.push('\n');
        let before = before.clone().unwrap_or_default();
        for line in &s.lines {
            let mark = if before.contains(line) { ' ' } else { '+' };
            push_marked(&mut out, mark, &wrap_trust_line(line));
        }
        for line in before.iter().filter(|l| !s.lines.contains(l)) {
            push_marked(&mut out, '-', &wrap_trust_line(line));
        }
        if s.lines.is_empty() {
            out.push_str(&format!(
                "    {}\n",
                crate::i18n::t!("trust-gate-nothing-trusted")
            ));
        }
    }
    out
}

fn project_source(dir: &Path, text: &str) -> Result<Source, String> {
    let file = dir.join("Tauto.eure");
    Ok(Source {
        title: crate::i18n::t!(
            "trust-gate-trust-section",
            path = file.display().to_string()
        ),
        lines: trust_lines(text).map_err(|e| file_error(&file.display().to_string(), e))?,
        path: dir.to_path_buf(),
    })
}

/// What the projects of `args` trust.
fn sources(args: &[String]) -> Result<Vec<Source>, String> {
    let mut out = Vec::new();
    for dir in project_dirs(args) {
        let file = dir.join("Tauto.eure");
        let text = std::fs::read_to_string(&file)
            .map_err(|e| file_error(&file.display().to_string(), e))?;
        out.push(project_source(&dir, &text)?);
    }
    Ok(out)
}

/// `path: error`, in the user's language.
fn file_error(path: &str, error: impl std::fmt::Display) -> String {
    crate::i18n::t!(
        "trust-gate-file-error",
        path = path,
        error = error.to_string()
    )
}

/// The folders of every `Tauto.eure` the command may read: the nearest one
/// above each path it is given (a FILE or a DIR, or the value of any option
/// that names an existing path), else above the current folder. `--tote NAME`
/// is a package name, not a path, so when it does not name an existing path
/// the working directory is used. Which option takes a value is not guessed
/// here: a path the command does not read as a project only asks about one
/// more `trust`, while a path skipped would let a project run unapproved.
fn project_dirs(args: &[String]) -> Vec<PathBuf> {
    let mut starts = Vec::new();
    let mut rest = args.iter().skip(1).take_while(|a| *a != "--");
    while let Some(a) = rest.next() {
        if let Some(v) = a.strip_prefix("--").and_then(|a| a.split_once('=')) {
            if Path::new(v.1).exists() {
                starts.push(PathBuf::from(v.1));
            }
        } else if !a.starts_with('-') && Path::new(a).exists() {
            starts.push(PathBuf::from(a));
        }
    }
    if starts.is_empty() {
        starts.extend(std::env::current_dir().ok());
    }
    let mut dirs: Vec<PathBuf> = Vec::new();
    for start in starts {
        let start = absolute(&start);
        let mut dir = if start.is_dir() {
            Some(start.as_path())
        } else {
            start.parent()
        };
        while let Some(d) = dir {
            if d.join("Tauto.eure").is_file() {
                if !dirs.iter().any(|x| x == d) {
                    dirs.push(d.to_path_buf());
                }
                break;
            }
            dir = d.parent();
        }
    }
    dirs
}

/// Every key under `trust`, one line per key, sorted.
fn trust_lines(text: &str) -> Result<Vec<String>, String> {
    let doc = eure_reader::parse_to_document(text, "Tauto.eure").map_err(|e| e.to_string())?;
    let NodeValue::Map(m) = &doc.node(doc.get_root_id()).content else {
        return Ok(Vec::new());
    };
    let Some((_, trust)) = m
        .iter()
        .find(|(k, _)| k.to_string().trim_matches('"') == "trust")
    else {
        return Ok(Vec::new());
    };
    let mut lines = Vec::new();
    match &doc.node(*trust).content {
        NodeValue::Map(t) => {
            for (k, v) in t.iter() {
                lines.push(format!(
                    "{}: {}",
                    k.to_string().trim_matches('"'),
                    render(&doc, *v)
                ));
            }
        }
        _ => lines.push(render(&doc, *trust)),
    }
    lines.sort();
    Ok(lines)
}

fn render(doc: &EureDocument, id: eure_document::document::NodeId) -> String {
    match &doc.node(id).content {
        NodeValue::Primitive(P::Text(t)) => t.as_str().to_string(),
        NodeValue::Primitive(P::Bool(b)) => b.to_string(),
        NodeValue::Array(items) => items
            .iter()
            .map(|i| render(doc, *i))
            .collect::<Vec<_>>()
            .join(", "),
        NodeValue::Map(m) => {
            let inner: Vec<String> = m
                .iter()
                .map(|(k, v)| format!("{} = {}", k.to_string().trim_matches('"'), render(doc, *v)))
                .collect();
            format!("{{ {} }}", inner.join("; "))
        }
        other => format!("{other:?}"),
    }
}

/// Writes `text` with `mark` before each of its lines, as `describe` shows a grant.
fn push_marked(out: &mut String, mark: char, text: &str) {
    for physical in text.lines() {
        out.push_str(&format!("  {mark} {physical}\n"));
    }
}

/// `line` as it is shown. A record or a list wider than [`tauto::fmt::WIDTH`]
/// breaks the way `tauto fmt` breaks a group that does not fit: the opening
/// stays with what precedes it, then one field or item a line. A line that
/// fits is returned unchanged.
fn wrap_trust_line(line: &str) -> String {
    layout_at(line, 0)
}

fn fits(indent: usize, text: &str) -> bool {
    indent + text.chars().count() <= tauto::fmt::WIDTH
}

/// Lays `text` out on a line that already uses `indent` columns. The first
/// line of the result has no indent of its own; a later line is indented
/// from column 0.
fn layout_at(text: &str, indent: usize) -> String {
    if fits(indent, text) {
        return text.to_string();
    }
    if let Some((prefix, inner, suffix)) = outer_record(text) {
        let fields = split_sep(inner, "; ");
        if fields.len() > 1 {
            let laid: Vec<String> = fields
                .into_iter()
                .map(|field| layout_at(&field, indent + 2))
                .collect();
            return block(prefix, &laid, suffix, indent);
        }
        if fields.len() == 1 {
            let laid = layout_at(&fields[0], indent + 2);
            if laid.contains('\n') {
                return block(prefix, &[laid], suffix, indent);
            }
        }
    }
    if let Some(broken) = break_commas(text, indent) {
        return broken;
    }
    text.to_string()
}

fn block(prefix: &str, fields: &[String], suffix: &str, indent: usize) -> String {
    let mut out = String::new();
    out.push_str(prefix);
    out.push_str("{\n");
    for (i, field) in fields.iter().enumerate() {
        write_field(&mut out, field, indent + 2, i + 1 < fields.len());
    }
    out.push_str(&" ".repeat(indent));
    out.push('}');
    out.push_str(suffix);
    out
}

fn write_field(out: &mut String, field: &str, indent: usize, semi: bool) {
    let lines: Vec<&str> = field.lines().collect();
    for (i, line) in lines.iter().enumerate() {
        if i == 0 {
            out.push_str(&" ".repeat(indent));
        }
        out.push_str(line);
        if semi && i + 1 == lines.len() {
            out.push(';');
        }
        out.push('\n');
    }
}

/// The outermost `{ … }` of `text`, as the text before it, inside it, and after it.
fn outer_record(text: &str) -> Option<(&str, &str, &str)> {
    let bytes = text.as_bytes();
    let open = bytes.iter().position(|b| *b == b'{')?;
    let mut depth = 0usize;
    for (i, byte) in bytes.iter().enumerate().skip(open) {
        match byte {
            b'{' => depth += 1,
            b'}' => {
                depth -= 1;
                if depth == 0 {
                    return Some((&text[..open], &text[open + 1..i], &text[i + 1..]));
                }
            }
            _ => {}
        }
    }
    None
}

/// Pieces of `text` separated by `sep` outside `{ }`.
fn split_sep(text: &str, sep: &str) -> Vec<String> {
    let bytes = text.as_bytes();
    let sep_bytes = sep.as_bytes();
    let mut out = Vec::new();
    let mut depth = 0usize;
    let mut start = 0usize;
    let mut i = 0usize;
    while i < bytes.len() {
        if bytes[i] == b'{' {
            depth += 1;
        } else if bytes[i] == b'}' && depth > 0 {
            depth -= 1;
        } else if depth == 0 && bytes[i..].starts_with(sep_bytes) {
            let piece = text[start..i].trim();
            if !piece.is_empty() {
                out.push(piece.to_string());
            }
            i += sep.len();
            start = i;
            continue;
        }
        i += 1;
    }
    let last = text[start..].trim();
    if !last.is_empty() {
        out.push(last.to_string());
    }
    out
}

/// A comma-separated list that does not fit, one item a line, as an argument
/// list. `None` when there is nothing to break.
fn break_commas(text: &str, indent: usize) -> Option<String> {
    let items = split_sep(text, ", ");
    if items.len() < 2 {
        return None;
    }
    let mut out = String::new();
    for (i, item) in items.iter().enumerate() {
        let child = if i == 0 { indent } else { indent + 2 };
        let laid = layout_at(item, child);
        let lines: Vec<&str> = laid.lines().collect();
        for (j, line) in lines.iter().enumerate() {
            if i > 0 && j == 0 {
                out.push_str(&" ".repeat(indent + 2));
            }
            out.push_str(line);
            let end = j + 1 == lines.len();
            if end && i + 1 < items.len() {
                out.push(',');
            }
            if i + 1 < items.len() || !end {
                out.push('\n');
            }
        }
    }
    Some(out)
}

fn absolute(path: &Path) -> PathBuf {
    std::fs::canonicalize(path).unwrap_or_else(|_| {
        std::env::current_dir()
            .map(|d| d.join(path))
            .unwrap_or_else(|_| path.to_path_buf())
    })
}

fn home() -> Option<PathBuf> {
    std::env::var_os("TAUTO_HOME")
        .map(PathBuf::from)
        .or_else(|| std::env::var_os("HOME").map(|h| PathBuf::from(h).join(".tauto")))
}

/// The snapshot of `path`: FNV-1a of the path names the file, and its first
/// line holds the path itself so that a collision reads as no snapshot.
fn snapshot_file(path: &Path) -> Option<PathBuf> {
    let mut h: u64 = 0xcbf29ce484222325;
    for b in path.to_string_lossy().bytes() {
        h = (h ^ b as u64).wrapping_mul(0x100000001b3);
    }
    Some(home()?.join("approved").join(format!("{h:016x}")))
}

fn load(path: &Path) -> Option<Vec<String>> {
    let text = std::fs::read_to_string(snapshot_file(path)?).ok()?;
    let mut lines = text.lines();
    (lines.next()? == path.to_string_lossy()).then(|| lines.map(String::from).collect())
}

fn save(path: &Path, lines: &[String]) -> Result<(), String> {
    let file = snapshot_file(path)
        .ok_or("no home folder to keep the approval in; set HOME or TAUTO_HOME")?;
    std::fs::create_dir_all(file.parent().unwrap())
        .map_err(|e| file_error(&file.display().to_string(), e))?;
    let mut text = format!("{}\n", path.to_string_lossy());
    for l in lines {
        text.push_str(l);
        text.push('\n');
    }
    std::fs::write(&file, text).map_err(|e| file_error(&file.display().to_string(), e))
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn every_trust_key_is_a_line() {
        let lines =
            trust_lines("trust {\n  extern = [\"b\", \"a\"]\n  commands = [\"git\"]\n}\n").unwrap();
        assert_eq!(lines, vec!["commands: git", "extern: b, a"]);
        assert!(trust_lines("name = \"x\"\n").unwrap().is_empty());
    }

    #[test]
    fn changes_are_marked() {
        let s = Source {
            title: "T".into(),
            path: PathBuf::new(),
            lines: vec!["extern: a, b".into()],
        };
        let shown = describe(&[(s, Some(vec!["extern: a".into()]))]);
        assert!(shown.contains("  + extern: a, b\n"), "{shown}");
        assert!(shown.contains("  - extern: a\n"), "{shown}");
    }

    #[test]
    fn every_given_project_is_asked_about() {
        let base = std::env::temp_dir().join(format!("tauto-gate-dirs-{}", std::process::id()));
        for p in ["a", "b"] {
            std::fs::create_dir_all(base.join(p)).unwrap();
            std::fs::write(base.join(p).join("Tauto.eure"), "").unwrap();
        }
        let a = base.join("a");
        let b = base.join("b");
        let args: Vec<String> = [
            "build",
            "--target",
            a.to_str().unwrap(),
            &format!("--tote={}", b.display()),
        ]
        .map(String::from)
        .to_vec();
        let dirs = project_dirs(&args);
        assert_eq!(
            dirs,
            vec![
                std::fs::canonicalize(&a).unwrap(),
                std::fs::canonicalize(&b).unwrap()
            ]
        );
        std::fs::remove_dir_all(&base).unwrap();
    }

    const WIDE_RUN: &str = "run: { read = ., ../other/totes/other-html/dom/host/dom.mjs; write = target, dist, host/dom.mjs; run = tauto, rm, pnpm; env = PORT, TAUTO_HOME, PATH; net = 127.0.0.1 }";

    #[test]
    fn a_wide_run_record_breaks_into_fields() {
        assert!(WIDE_RUN.chars().count() > tauto::fmt::WIDTH);
        let shown = wrap_trust_line(WIDE_RUN);
        assert_eq!(
            shown,
            "\
run: {
  read = ., ../other/totes/other-html/dom/host/dom.mjs;
  write = target, dist, host/dom.mjs;
  run = tauto, rm, pnpm;
  env = PORT, TAUTO_HOME, PATH;
  net = 127.0.0.1
}"
        );
        assert_eq!(record_fields(WIDE_RUN), record_fields(&shown));
        assert!(
            shown
                .lines()
                .all(|l| l.chars().count() <= tauto::fmt::WIDTH)
        );
    }

    #[test]
    fn a_record_that_fits_stays_on_one_line() {
        let line = "run: { env = HOME }";
        assert_eq!(wrap_trust_line(line), line);
    }

    #[test]
    fn a_wide_list_breaks_like_an_argument_list() {
        let item = "abcdefghij";
        let items = vec![item; 12];
        let line = format!("extern: {}", items.join(", "));
        assert!(line.chars().count() > tauto::fmt::WIDTH);
        let mut expect = format!("extern: {item},\n");
        for (i, it) in items.iter().enumerate().skip(1) {
            expect.push_str("  ");
            expect.push_str(it);
            if i + 1 < items.len() {
                expect.push(',');
                expect.push('\n');
            }
        }
        let shown = wrap_trust_line(&line);
        assert_eq!(shown, expect);
        assert!(
            shown
                .lines()
                .all(|line| line.chars().count() <= tauto::fmt::WIDTH)
        );
    }

    #[test]
    fn showing_a_wide_run_keeps_the_grant_and_the_approval() {
        let text = "\
trust {
  run {
    read = [\".\", \"../other/totes/other-html/dom/host/dom.mjs\"]
    write = [\"target\", \"dist\", \"host/dom.mjs\"]
    run = [\"tauto\", \"rm\", \"pnpm\"]
    env = [\"PORT\", \"TAUTO_HOME\", \"PATH\"]
    net = [\"127.0.0.1\"]
  }
}
";
        let lines = trust_lines(text).unwrap();
        assert_eq!(lines, vec![WIDE_RUN.to_string()]);
        let fresh = describe(&[(
            Source {
                title: "T".into(),
                path: PathBuf::new(),
                lines: lines.clone(),
            },
            None,
        )]);
        assert!(fresh.contains("  + run: {\n"), "{fresh}");
        assert!(fresh.contains("  +   read = ., ../other/totes/other-html/dom/host/dom.mjs;\n"));
        assert!(
            fresh
                .lines()
                .all(|l| l.chars().count() <= tauto::fmt::WIDTH),
            "{fresh}"
        );
        let again = describe(&[(
            Source {
                title: "T".into(),
                path: PathBuf::new(),
                lines: lines.clone(),
            },
            Some(lines),
        )]);
        assert!(again.contains("   run: {\n"), "{again}");
        assert!(
            !again
                .lines()
                .any(|l| l.starts_with("  +") || l.starts_with("  -")),
            "{again}"
        );
    }

    /// The fields of the outermost record, with the line breaks of a wrapped
    /// record read as spaces.
    fn record_fields(text: &str) -> Vec<String> {
        let flat = text.replace('\n', " ");
        let (_, inner, _) = outer_record(&flat).unwrap();
        split_sep(inner, "; ")
    }
}
