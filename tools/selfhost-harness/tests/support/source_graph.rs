//! The host parser and import resolver over a bundle's original source bytes.
//! The package loader represents imports of prelude modules with empty stubs.
use std::collections::HashSet;
use std::path::{Path, PathBuf};

pub fn originals(root: &Path, entries: &[PathBuf]) -> Vec<PathBuf> {
    fn visit(root: &Path, path: &Path, seen: &mut HashSet<PathBuf>, order: &mut Vec<PathBuf>) {
        let path = path.canonicalize().unwrap();
        assert!(path.starts_with(root), "{}", path.display());
        if !seen.insert(path.clone()) {
            return;
        }
        let source = std::fs::read_to_string(&path).unwrap();
        let parsed = tauto_parse::parse_program_as_written(&source).unwrap();
        for stmt in parsed.stmts {
            if let tauto_surface::surface::Stmt::Import {
                path: name, module, ..
            } = stmt
            {
                let target = tauto::stdlib::import_target(&path, &name, module).unwrap();
                let disk_path = match target.strip_prefix(tauto::stdlib::ROOT) {
                    Ok(rel) => root.join("std").join(rel),
                    Err(_) => target,
                };
                visit(root, &disk_path, seen, order);
            }
        }
        order.push(path);
    }
    let mut seen = HashSet::new();
    let mut order = Vec::new();
    for entry in entries {
        visit(root, entry, &mut seen, &mut order);
    }
    order
}
