//! The command line finds the oleans of the Lake project it runs in.

use std::{
    fs,
    path::Path,
    process::{Command, Output},
};

/// Copy a fixture module into `dir`, with the `.server` and `.private` parts if it has them.
fn olean(dir: &Path, module: &str) {
    let cases = Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/cases/build");
    fs::create_dir_all(dir).unwrap();
    for part in ["olean", "olean.server", "olean.private"] {
        let name = format!("{module}.{part}");
        if cases.join(&name).is_file() {
            fs::copy(cases.join(&name), dir.join(&name)).unwrap();
        }
    }
}

fn export(cwd: &Path, elan: &Path, lean_path: Option<&Path>) -> Output {
    let mut cmd = Command::new(env!("CARGO_BIN_EXE_olean-export"));
    cmd.args(["Top", "Extra", "-q"])
        .current_dir(cwd)
        .env("ELAN_HOME", elan)
        .env_remove("LEAN_PATH")
        .env_remove("LEAN_SYSROOT");
    if let Some(path) = lean_path {
        cmd.env("LEAN_PATH", path);
    }
    cmd.output().unwrap()
}

#[test]
fn finds_build_packages_and_toolchain() {
    let tmp = tempfile::tempdir().unwrap();
    let (root, elan) = (tmp.path().join("project"), tmp.path().join("elan"));
    let (sub, empty) = (root.join("a/b"), tmp.path().join("empty"));
    fs::create_dir_all(&sub).unwrap();
    fs::create_dir_all(&empty).unwrap();
    fs::write(root.join("lean-toolchain"), "leanprover/lean4:v4.35.0\n").unwrap();
    olean(&root.join(".lake/build/lib/lean"), "Top");
    olean(
        &root.join(".lake/packages/base/.lake/build/lib/lean"),
        "Base",
    );
    olean(
        &elan.join("toolchains/leanprover--lean4---v4.35.0/lib/lean"),
        "Extra",
    );

    let out = export(&sub, &elan, None);
    assert!(
        out.status.success(),
        "{}",
        String::from_utf8_lossy(&out.stderr)
    );

    // `LEAN_PATH` replaces the project, and outside a project there is nothing to search.
    assert!(!export(&sub, &elan, Some(&empty)).status.success());
    let out = export(&empty, &elan, None);
    assert!(String::from_utf8_lossy(&out.stderr).contains("no oleans found"));
}
