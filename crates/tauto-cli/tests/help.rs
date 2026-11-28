use std::process::Command;

#[test]
fn top_level_help_and_version_succeed_on_stdout() {
    for flag in ["--help", "-h", "help"] {
        let out = Command::new(env!("CARGO_BIN_EXE_tauto"))
            // The messages below are the English ones, whatever the language here.
            .env("TAUTO_LANG", "en")
            .arg(flag)
            .output()
            .unwrap();
        assert!(out.status.success());
        assert!(out.stderr.is_empty());
        let text = String::from_utf8(out.stdout).unwrap();
        for command in [
            "tauto run",
            "tauto test",
            "tauto bench",
            "tauto doc",
            "tauto build",
            "tauto syntax",
            "tauto macro",
            "tauto bind",
            "tauto --help",
            "tauto --version",
        ] {
            assert!(text.contains(command), "{command}: {text}");
        }
    }
    for flag in ["--version", "-V"] {
        let out = Command::new(env!("CARGO_BIN_EXE_tauto"))
            // The messages below are the English ones, whatever the language here.
            .env("TAUTO_LANG", "en")
            .arg(flag)
            .output()
            .unwrap();
        assert!(out.status.success());
        assert!(out.stderr.is_empty());
        // The version, and the commit it was built from when built in a git checkout:
        // `tauto 0.1.0 (abc1234 2000-01-01)`, `-dirty` after the commit for a changed tree.
        let text = String::from_utf8(out.stdout).unwrap();
        let version = format!("tauto {}", env!("CARGO_PKG_VERSION"));
        let rest = text.strip_prefix(&version).unwrap().trim_end();
        assert!(text.ends_with('\n'));
        if !rest.is_empty() {
            let inner = rest
                .strip_prefix(" (")
                .and_then(|r| r.strip_suffix(')'))
                .unwrap();
            let commit = inner.split(' ').next().unwrap();
            let commit = commit.strip_suffix("-dirty").unwrap_or(commit);
            assert_eq!(commit.len(), 7, "{text}");
            assert!(commit.chars().all(|c| c.is_ascii_hexdigit()), "{text}");
        }
    }
    let out = Command::new(env!("CARGO_BIN_EXE_tauto"))
        .args(["--version", "--json"])
        .output()
        .unwrap();
    assert!(out.status.success());
    let json = String::from_utf8(out.stdout).unwrap();
    assert!(
        json.starts_with(&format!(
            r#"{{"version":"{}","commit":"#,
            env!("CARGO_PKG_VERSION")
        )),
        "{json}"
    );
    assert!(json.contains(r#""dirty":"#), "{json}");
    for args in [
        vec!["--not-a-command"],
        vec!["--version", "extra"],
        vec!["--json"],
        vec![],
    ] {
        let out = Command::new(env!("CARGO_BIN_EXE_tauto"))
            // The messages below are the English ones, whatever the language here.
            .env("TAUTO_LANG", "en")
            .args(args)
            .output()
            .unwrap();
        assert_eq!(out.status.code(), Some(2));
        assert!(out.stdout.is_empty());
        assert!(String::from_utf8_lossy(&out.stderr).contains("usage: tauto"));
    }
}
