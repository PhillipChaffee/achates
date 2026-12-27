//! Tests of the goals written out whole.

use super::{Marks, WHOLES, whole};
use crate::equiv::lean::Def;

fn def(name: &str, params: &[(&str, &str)], body: &str) -> Def {
    Def {
        name: name.to_owned(),
        params: params
            .iter()
            .map(|(n, t)| ((*n).to_owned(), (*t).to_owned()))
            .collect(),
        ret: String::new(),
        body: body.to_owned(),
        axiom: false,
        text: String::new(),
    }
}

#[test]
fn a_goal_takes_a_function_by_its_types_and_operations() {
    let body = "  let mut s_v : Ptr := s\n  let mut b_v : Ptr := b\n  let mut n_v : I32 := n\n  \
                let t1 : Ptr ← Ptr.add s_v 1 80\n  let t2 : Ptr ← Mem.load Ptr t1\n  \
                let mut c : Ptr := t2\n  Ext.avio_write.call c b_v n_v\n  \
                Ext.avio_flush.call c\n  let t3 : Ptr ← Ptr.add c 1 84\n  \
                let t4 : I32 ← Mem.load I32 t3\n  if (t4 != 0) then\n    \
                return (SInt.ofInt 32 (-1))\n  return n_v\n";
    let c = [("fuel", "Nat"), ("s", "Ptr"), ("b", "Ptr"), ("n", "I32")];
    let r = [
        ("hostHostInst", "host.Host H"),
        ("h", "H"),
        ("s", "stream_h.Stream"),
        ("buffer", "Slice Std.U8"),
        ("len", "Std.I32"),
    ];
    let (c_def, r_def) = (def("S.put", &c, body), def("r.put", &r, ""));
    assert!(whole(&c_def, &r_def).is_some_and(|w| w.tactic.starts_with("sim_avio_write ")));
    // One operation more, or another type, is another function.
    let more = def("S.put", &c, &format!("{body}  Ext.avio_flush.call c\n"));
    assert!(whole(&more, &r_def).is_none());
    assert!(whole(&c_def, &def("r.put", &r[..4], "")).is_none());
}

#[test]
fn a_name_that_is_not_there_is_said() {
    let marks = Marks(vec![("C".to_owned(), "S.f".to_owned())]);
    assert_eq!(marks.fill("(@C@ fuel)"), Ok("(S.f fuel)".to_owned()));
    assert_eq!(
        marks.fill("@C@ by @S0@"),
        Err("nothing for `S0`".to_owned())
    );
}

#[test]
fn every_goal_names_a_module_that_is_there() {
    assert!(WHOLES.iter().all(|w| !w.preconditions.is_empty()));
    let root = std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("equiv");
    for (module, file) in WHOLES.iter().flat_map(|w| w.modules) {
        let own = file.strip_prefix("stream/").unwrap_or(file);
        assert_eq!(format!("{}.lean", module.replace('.', "/")), own);
        assert!(root.join(file).is_file(), "{file}");
    }
}
