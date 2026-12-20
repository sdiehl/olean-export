use olean_export::{extension::Reducibility, object::Kind, Module};
use std::{fs, path::PathBuf};

fn fixture(lean: &str) -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .join("tests/cases/ext")
        .join(lean)
        .join("Attrs.olean")
}

/// `tests/cases/ext/Attrs.lean` as each toolchain compiled it (`just ext`).
#[test]
fn decodes_extensions() {
    let json = |lean| {
        let ext = Module::open(&fixture(lean)).unwrap().decoded().unwrap();
        serde_json::to_string_pretty(&ext).unwrap()
    };
    let new = json("4.38.0-rc1");
    insta::assert_snapshot!(new);
    // Lean 4.38 trims docstrings
    assert_eq!(json("4.35.0").replace(". \"", ".\""), new);
}

#[test]
fn walks_raw_objects() {
    let path = fixture("4.38.0-rc1");
    let mapped = Module::open(&path).unwrap();
    let owned = Module::from_bytes([fs::read(&path).unwrap()]).unwrap();
    assert_eq!(mapped.header().version, "4.38.0-rc1");
    for m in [&mapped, &owned] {
        let root = m.root();
        assert_eq!(root.kind().unwrap(), Kind::Ctor);
        assert!(root.field(root.len().unwrap()).is_err() && root.as_str().is_err());
        let names: Vec<_> = root.field(1).unwrap().as_array().unwrap();
        assert_eq!(names.len(), m.constants().unwrap().len());
        assert!(names.iter().any(|n| n.as_name().unwrap() == "Attrs.secret"));
        let status = m.extension("reducibilityCore").unwrap().unwrap();
        assert!(status.tree(2).unwrap().contains("`Attrs.secret"));
        assert!(m
            .reducibility()
            .unwrap()
            .contains(&("Attrs.secret".into(), Reducibility::Irreducible)));
    }
}

/// A damaged file is an error or a wrong answer, never a panic or a hang.
#[test]
fn survives_damage() {
    let good = fs::read(fixture("4.38.0-rc1")).unwrap();
    let mut seed = 0x9e37_79b9_7f4a_7c15_u64;
    let mut next = || {
        seed ^= seed << 13;
        seed ^= seed >> 7;
        seed ^= seed << 17;
        seed
    };
    for _ in 0..400 {
        let mut bad = good.clone();
        for _ in 0..=next() % 4 {
            let at = usize::try_from(next()).unwrap_or(0) % bad.len();
            bad[at] = next().to_le_bytes()[0];
        }
        if let Ok(m) = Module::from_bytes([bad]) {
            let _ = m.decoded();
            let _ = m.root().tree(6);
        }
    }
}
