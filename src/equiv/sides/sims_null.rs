//! The step template of a callee's theorem at a NULL out-pointer
//! (`Equiv/SimNull.lean`).

use super::super::Def;
use super::super::calls::Summary;
use super::ops;

/// The module of the template's facts and tactic.
pub(crate) const MODULE: &str = "Equiv.SimNull";

/// A `bstr` split in two by a callee, whose out-pointer is the function's
/// own or a local where that is NULL; `(bstr){0}` where another callee
/// says that it is not to be split.
const SPLIT: &str = "Mem.alloca Mem.alloca Mem.alloca Mem.alloca do Mem.storeAgg let Mem.loadAgg \
    call if Mem.undefine Mem.store Ptr.add Mem.zero Mem.loadAgg return Mem.undefine Mem.loadAgg \
    let if!= set else Mem.undefine Mem.store Ptr.add Mem.zero set call Mem.loadAgg return \
    Mem.popFrame pure";

/// The theorem `h` of the function `c`, proved by the template where it is
/// one at NULL (`blocks::at_null`) that the template takes. `c`'s own
/// script runs the write through the out-pointer, which a local takes the
/// place of here. The callees' theorems and the literals stay as that
/// script has them.
pub(super) fn at_null(mut h: Summary, c: &Def) -> Summary {
    let ops: Vec<String> = ops(&c.body)
        .into_iter()
        // A callee of the other selection is a value of an instance.
        .map(|o| if o.starts_with("Ext.") { "call".to_owned() } else { o })
        .collect();
    if ops.join(" ") != SPLIT.split_whitespace().collect::<Vec<_>>().join(" ")
        || !h.statement.contains(" Achates.Ptr.null)")
    {
        return h;
    }
    let kept: Vec<&str> = h
        .tactic
        .lines()
        .take_while(|l| {
            [" ", "have ", "static_strings "]
                .iter()
                .any(|p| l.starts_with(p))
        })
        .collect();
    let theorems: Vec<&str> = kept
        .iter()
        .filter_map(|l| l.strip_prefix("have ")?.split_whitespace().next())
        .collect();
    let ([test, cut], Some((p, _))) = (&theorems[..], c.params.iter().find(|(n, _)| n != "fuel"))
    else {
        return h;
    };
    h.tactic = format!(
        "{}\nsim_split_null h_{p} {p} s_{p} short h_{p}_short statics h_statics test {test} cut \
         {cut} port {}",
        kept.join("\n"),
        h.rust
    );
    h.imports.push(MODULE.to_owned());
    h.restated = None;
    h
}
