//! `tauto proof-status`: how far the proofs of the `.taut` files under a path
//! have come, as counts that can be compared from run to run, in total and
//! for each file.
//!
//! The status fails closed: a path with no `.taut` file under it proves
//! nothing, so it is not a success. With `strict`, anything short of every
//! declaration checked by the kernel alone (an axiom used or declared, a hole,
//! a skipped declaration) fails too, so that one run over a whole tote is the
//! gate a CI needs.
use std::collections::BTreeSet;
use std::path::{Path, PathBuf};

use crate::check::Verdict;
use crate::report::{self, Json};

/// The counts of one file, or of all of them.
#[derive(Default, Clone, Debug)]
pub struct Counts {
    pub ok: usize,
    pub incomplete: usize,
    pub failed: usize,
    pub skipped: usize,
    pub holes: usize,
    pub axioms: BTreeSet<String>,
    pub externs: usize,
}

/// One file under the path: where it is, relative to the path, and its counts;
/// `unread` when it could not be read at all.
#[derive(Clone, Debug)]
pub struct FileStatus {
    pub path: String,
    pub counts: Counts,
    pub unread: bool,
}

#[derive(Clone, Debug)]
pub struct Status {
    pub files: Vec<FileStatus>,
    pub total: Counts,
}

/// Why a run did not succeed, in the order they are checked.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Breach {
    /// No `.taut` file under the path.
    NoFiles,
    Failed,
    Unread,
    /// `strict` only.
    Axioms,
    /// `strict` only.
    Incomplete,
    /// `strict` only.
    Skipped,
}

impl Breach {
    pub fn key(self) -> &'static str {
        match self {
            Breach::NoFiles => "no_files",
            Breach::Failed => "failed",
            Breach::Unread => "unread",
            Breach::Axioms => "axioms",
            Breach::Incomplete => "incomplete",
            Breach::Skipped => "skipped",
        }
    }
}

/// The `.taut` files under `dir`, in name order, without hidden directories
/// and `target`. With `every_dir`, those are read too and symbolic links are
/// not followed.
pub fn taut_files(dir: &Path, every_dir: bool, out: &mut Vec<PathBuf>) {
    let Ok(read) = std::fs::read_dir(dir) else {
        return;
    };
    let mut entries: Vec<_> = read
        .flatten()
        .filter(|e| !every_dir || !e.file_type().is_ok_and(|t| t.is_symlink()))
        .map(|e| e.path())
        .collect();
    entries.sort();
    for path in entries {
        let name = path.file_name().and_then(|n| n.to_str()).unwrap_or("");
        if path.is_dir() {
            if every_dir || (!name.starts_with('.') && name != "target") {
                taut_files(&path, every_dir, out);
            }
        } else if path.extension().is_some_and(|e| e == "taut") {
            out.push(path);
        }
    }
}

/// The status of `path`: every `.taut` file under it when it is a directory,
/// or the file itself.
pub fn status(path: &Path) -> Status {
    let mut files = Vec::new();
    if path.is_dir() {
        taut_files(path, false, &mut files);
    } else {
        files.push(path.to_path_buf());
    }
    let mut status = Status {
        files: Vec::new(),
        total: Counts::default(),
    };
    for file in &files {
        let shown = file
            .strip_prefix(path)
            .ok()
            .filter(|p| !p.as_os_str().is_empty())
            .unwrap_or(file)
            .to_string_lossy()
            .replace('\\', "/");
        let (counts, unread) = match file_counts(file) {
            Some(c) => (c, false),
            None => (Counts::default(), true),
        };
        status.total.add(&counts);
        status.files.push(FileStatus {
            path: shown,
            counts,
            unread,
        });
    }
    status
}

/// Counts the declarations of `file` itself; what it imports is counted
/// under the file that declares it, when that file is under the path too.
fn file_counts(file: &Path) -> Option<Counts> {
    let report = report::check_report(file, None).ok()?;
    let mut counts = Counts::default();
    let own = file.canonicalize().unwrap_or_else(|_| file.to_path_buf());
    for e in report.entries.iter().filter(|e| e.file == own) {
        match &e.entry.verdict {
            Verdict::Checked { axioms } => {
                counts.ok += 1;
                counts.axioms.extend(axioms.iter().map(ToString::to_string));
            }
            Verdict::Incomplete { holes, .. } => {
                counts.incomplete += 1;
                counts.holes += holes.len();
            }
            Verdict::Failed(_) => counts.failed += 1,
            Verdict::Skipped(_) => counts.skipped += 1,
        }
    }
    let shown = format!("({}:", own.display());
    counts.externs = report
        .externs()
        .iter()
        .filter(|e| e.contains(&shown))
        .count();
    Some(counts)
}

impl Counts {
    fn add(&mut self, other: &Counts) {
        self.ok += other.ok;
        self.incomplete += other.incomplete;
        self.failed += other.failed;
        self.skipped += other.skipped;
        self.holes += other.holes;
        self.axioms.extend(other.axioms.iter().cloned());
        self.externs += other.externs;
    }

    fn fields(&self) -> Vec<(&'static str, Json)> {
        vec![
            ("ok", Json::Num(self.ok)),
            ("incomplete", Json::Num(self.incomplete)),
            ("holes", Json::Num(self.holes)),
            ("failed", Json::Num(self.failed)),
            ("skipped", Json::Num(self.skipped)),
            ("axioms", strs(self.axioms.iter())),
            ("externs", Json::Num(self.externs)),
        ]
    }
}

fn strs<'a>(v: impl Iterator<Item = &'a String>) -> Json {
    Json::Arr(v.map(|s| Json::Str(s.clone())).collect())
}

impl Status {
    pub fn unread(&self) -> Vec<&str> {
        self.files
            .iter()
            .filter(|f| f.unread)
            .map(|f| f.path.as_str())
            .collect()
    }

    /// What keeps this run from succeeding; empty when it succeeds.
    pub fn breaches(&self, strict: bool) -> Vec<Breach> {
        let t = &self.total;
        let mut out = Vec::new();
        if self.files.is_empty() {
            out.push(Breach::NoFiles);
        }
        if t.failed > 0 {
            out.push(Breach::Failed);
        }
        if self.files.iter().any(|f| f.unread) {
            out.push(Breach::Unread);
        }
        if strict {
            if !t.axioms.is_empty() {
                out.push(Breach::Axioms);
            }
            if t.incomplete > 0 {
                out.push(Breach::Incomplete);
            }
            if t.skipped > 0 {
                out.push(Breach::Skipped);
            }
        }
        out
    }

    /// 0 for success; 3 when, without `strict`, only holes are left; 1
    /// otherwise.
    pub fn exit_code(&self, strict: bool) -> u8 {
        if !self.breaches(strict).is_empty() {
            1
        } else if self.total.incomplete > 0 {
            3
        } else {
            0
        }
    }

    pub fn json(&self, strict: bool) -> Json {
        let mut fields = vec![("files", Json::Num(self.files.len()))];
        fields.extend(self.total.fields());
        fields.push((
            "unread",
            Json::Arr(
                self.unread()
                    .into_iter()
                    .map(|s| Json::Str(s.to_string()))
                    .collect(),
            ),
        ));
        fields.push((
            "by_file",
            Json::Arr(
                self.files
                    .iter()
                    .map(|f| {
                        let mut o = vec![("path", Json::Str(f.path.clone()))];
                        o.extend(f.counts.fields());
                        o.push(("unread", Json::Bool(f.unread)));
                        Json::Obj(o)
                    })
                    .collect(),
            ),
        ));
        fields.push(("strict", Json::Bool(strict)));
        fields.push((
            "breaches",
            Json::Arr(
                self.breaches(strict)
                    .into_iter()
                    .map(|b| Json::Str(b.key().to_string()))
                    .collect(),
            ),
        ));
        Json::Obj(fields)
    }
}
