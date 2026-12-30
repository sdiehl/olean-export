use olean_export::{
    blean::{self, Blean},
    ndjson::{self, Ndjson},
    record::{Decl, Table},
    Env, Exporter, Record,
};
use std::path::PathBuf;

fn exports(module: &str) -> (Vec<u8>, Vec<u8>, olean_export::Counts) {
    let build = PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("tests/cases/build");
    let env = Env::load(&[build], &[module]).unwrap();
    let mut ex = Exporter::new(&env, Vec::new());
    ex.meta().unwrap();
    ex.all().unwrap();
    let json = ex.finish().unwrap();
    let mut ex = Exporter::with_sink(&env, Blean::new(Vec::new()));
    ex.meta().unwrap();
    ex.all().unwrap();
    let counts = ex.counts();
    (json, ex.finish().unwrap(), counts)
}

#[test]
fn round_trip() {
    for module in ["Base", "Extra", "Top"] {
        let (json, bin, counts) = exports(module);
        assert!(blean::sniff(&bin));
        assert_eq!(blean::counts(&bin).unwrap(), counts);
        assert_eq!(blean::read(&bin, Ndjson::new(Vec::new())).unwrap(), json);
        assert_eq!(
            ndjson::read(&json[..], Blean::new(Vec::new())).unwrap(),
            bin
        );
        assert!(
            bin.len() < json.len() / 3,
            "{module}: {} vs {}",
            bin.len(),
            json.len()
        );
    }
}

#[test]
fn info() {
    let (_, bin, counts) = exports("Top");
    let mut infos = Vec::new();
    for e in blean::entries(&bin).unwrap() {
        let (r, info) = e.unwrap();
        assert_eq!(info.is_some(), r.table() == Some(Table::Exprs));
        infos.extend(info);
        if let Record::Decl(Decl::Thm { head, .. } | Decl::Def { head, .. }) = &r {
            assert_eq!(infos[usize::try_from(head.ty).unwrap()].loose_bvar_range, 0);
        }
    }
    assert_eq!(infos.len(), usize::try_from(counts.exprs).unwrap());
    let mut hashes: Vec<u64> = infos.iter().map(|i| i.hash).collect();
    hashes.sort_unstable();
    hashes.dedup();
    assert_eq!(hashes.len(), infos.len(), "distinct terms hash apart");
}

#[test]
fn truncated() {
    let (_, bin, _) = exports("Base");
    for cut in [8, bin.len() / 2, bin.len() - 1] {
        assert!(blean::read(&bin[..cut], Ndjson::new(Vec::new())).is_err());
    }
    let mut extra = bin;
    extra.push(0);
    assert!(blean::read(&extra, Ndjson::new(Vec::new())).is_err());
}

/// A wide build reads a narrow file, and a narrow build names the fix for a wide one.
#[test]
fn widths() {
    let (json, bin, counts) = exports("Top");
    let wide = bin[7] & blean::WIDE != 0;
    let mut other = bin[..bin.len() - if wide { 24 } else { 12 }].to_vec();
    other[7] ^= blean::WIDE;
    for n in [counts.names, counts.levels, counts.exprs] {
        let mut word = [0; 8];
        let le = n.to_le_bytes();
        word[..le.len()].copy_from_slice(&le);
        other.extend(&word[..if wide { 4 } else { 8 }]);
    }
    assert!(blean::sniff(&other));
    let read = blean::read(&other, Ndjson::new(Vec::new()));
    if wide {
        assert_eq!(read.unwrap(), json);
        assert_eq!(blean::counts(&other).unwrap(), counts);
    } else {
        assert!(read.unwrap_err().to_string().contains("wide-ids"));
        assert!(blean::counts(&other).is_err());
    }
}

/// The records only format 3.2.0 has, and `mdata` in the shape the official parser reads.
#[test]
fn format_3_2_records() {
    let json = concat!(
        r#"{"meta":{"format":{"version":"3.2.0"}}}"#,
        "\n",
        r#"{"byteArrayVal":"00ff10","ie":0}"#,
        "\n",
        r#"{"ie":1,"mdata":{"data":{},"expr":0}}"#,
        "\n",
    );
    let bin = ndjson::read(json.as_bytes(), Blean::new(Vec::new())).unwrap();
    let back = blean::read(&bin, Ndjson::new(Vec::new())).unwrap();
    assert_eq!(String::from_utf8(back).unwrap(), json);
    assert!(ndjson::read(
        &br#"{"byteArrayVal":"0G","ie":0}"#[..],
        Ndjson::new(Vec::new())
    )
    .is_err());
}

/// A compressed export reads, hashes and names its meta as the plain one does.
#[cfg(feature = "zstd")]
#[test]
fn zstd() {
    use olean_export::{join, zst};
    let (json, bin, _) = exports("Top");
    for plain in [&json, &bin] {
        let packed = zstd::encode_all(&plain[..], 3).unwrap();
        assert!(zst::sniff(&packed) && !zst::sniff(plain));
        assert_eq!(zst::is_blean(&packed).unwrap(), blean::sniff(plain));
        assert_eq!(
            olean_export::read(&packed, Ndjson::new(Vec::new())).unwrap(),
            json
        );
        assert_eq!(join::hash(&packed), join::hash(plain));
        assert_eq!(join::meta(&packed).unwrap(), join::meta(plain).unwrap());
        assert!(olean_export::read(&packed[..packed.len() / 2], Ndjson::new(Vec::new())).is_err());
    }
}
