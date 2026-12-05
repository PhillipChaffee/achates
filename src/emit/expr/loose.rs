//! Members of packed records. GNU C lets a record be packed, and libav's
//! unaligned reads (`AV_RN64`) go through the member of a packed union:
//! the member may sit at any address, so the access asks only for the
//! alignment the record and the member's offset in it give, not for the
//! alignment of the member's type. A plain `Mem.load` would ask for the
//! type's alignment and report undefined behaviour C does not have.

use super::{Expr, ExprKind, FnEmitter, K, Lv, QualType};
use crate::emit::layout::FieldAt;
use crate::types::Type;

/// The alignment of an address `off` bytes past one aligned to `known`.
const fn aligned_to(known: u64, off: u64) -> u64 {
    if off == 0 {
        known
    } else {
        let low = 1 << off.trailing_zeros();
        if low < known { low } else { known }
    }
}

impl FnEmitter<'_> {
    fn natural_align(&mut self, t: &QualType) -> u64 {
        self.size_align(t).map_or(1, |x| x.1)
    }

    /// The member `field` named by the expression `e`, through a pointer
    /// when `arrow`, of the record `base` gives.
    pub(crate) fn member_of(&mut self, e: &Expr, base: &Expr, field: &str, arrow: bool) -> Lv {
        let rec = if arrow {
            let Type::Pointer(rec) = &base.ty.ty else {
                return Lv::Mem(self.refuse("`->` on a non-pointer"), 0);
            };
            rec.as_ref().clone()
        } else {
            base.ty.clone()
        };
        let at = self.field_at(&rec, field, &e.ty);
        let (ptr, off, known) = match if arrow {
            Lv::Mem(self.rv(base), 0)
        } else {
            self.lv(base)
        } {
            Lv::Mem(p, o) => (p, o, self.natural_align(&rec)),
            Lv::Loose { ptr, off, align } => (ptr, off, align),
            _ => return Lv::Mem(self.refuse("member of a scalar or of a bit-field"), 0),
        };
        self.member_at(ptr, off, known, at, &e.ty)
    }

    /// The member at `at` of a record at `ptr + off` whose address is
    /// aligned to `known`: loose when that leaves it less aligned than its
    /// type `t` asks.
    fn member_at(&mut self, ptr: String, off: u64, known: u64, at: FieldAt, t: &QualType) -> Lv {
        let FieldAt::Bytes(at_byte) = at else {
            return Self::member_lv(ptr, off, at);
        };
        let align = aligned_to(known, at_byte);
        if align < self.natural_align(t) {
            Lv::Loose {
                ptr,
                off: off + at_byte,
                align,
            }
        } else {
            Lv::Mem(ptr, off + at_byte)
        }
    }

    /// The alignment of the member at byte `at_byte` of a record of type
    /// `rec`, when that is less than its type `t` asks.
    pub(crate) fn loose_member(
        &mut self,
        rec: &QualType,
        at_byte: u64,
        t: &QualType,
    ) -> Option<u64> {
        let known = self.natural_align(rec);
        let align = aligned_to(known, at_byte);
        (align < self.natural_align(t)).then_some(align)
    }

    /// Initialises a member of a packed record at `ptr + off`, aligned to
    /// `align`, with `init`.
    pub(crate) fn init_loose(
        &mut self,
        ptr: &str,
        off: u64,
        align: u64,
        t: &QualType,
        init: &Expr,
    ) {
        let e = match &init.kind {
            ExprKind::InitList { elems, .. } => match elems.as_slice() {
                [one] => one,
                _ => init,
            },
            _ => init,
        };
        match (&e.kind, self.kind(t)) {
            // Zeroing writes bytes, which asks for no alignment.
            (ExprKind::ImplicitValueInit, _) => self.init_at(ptr, off, t, e),
            (ExprKind::InitList { .. }, _) | (_, K::Agg) => {
                self.refuse("initialiser of a record or array in a packed record");
            }
            _ => {
                let v = self.rv(e);
                self.store_loose(ptr, off, align, t, &v);
            }
        }
    }

    pub(crate) fn load_loose(&mut self, ptr: &str, off: u64, align: u64, t: &QualType) -> String {
        let p = self.at(ptr, off);
        let Some((size, _)) = self.size_align(t) else {
            return "default".into();
        };
        match self.kind(t) {
            K::Agg => self.bind("Agg", &format!("Mem.loadAgg {p} {size} {align}")),
            K::Void | K::Bad => self.refuse("load of a value without a type"),
            _ => {
                let ty = self.lty(t);
                self.bind(
                    &ty,
                    &format!(
                        "Mem.loadBytes {p} {size} {align} >>= fun bs => monadLift (CVal.decode bs)"
                    ),
                )
            }
        }
    }

    pub(crate) fn store_loose(&mut self, ptr: &str, off: u64, align: u64, t: &QualType, v: &str) {
        let p = self.at(ptr, off);
        match self.kind(t) {
            K::Agg => self.line(format!("Mem.storeAgg {p} {v} {align}")),
            // `Mem.store` refuses a NaN, whose bytes the model does not
            // keep; the bytes written here would lose that refusal.
            K::Float(_) => {
                self.refuse("store of a floating value to a member of a packed record");
            }
            K::Void | K::Bad => {
                self.refuse("store of a value without a type");
            }
            _ => self.line(format!("Mem.storeBytes {p} (CVal.encode {v}) {align}")),
        }
    }
}

#[cfg(test)]
mod tests {
    use super::aligned_to;

    #[test]
    fn an_offset_lowers_the_alignment_to_its_lowest_bit() {
        assert_eq!(aligned_to(8, 0), 8);
        assert_eq!(aligned_to(8, 4), 4);
        assert_eq!(aligned_to(8, 24), 8);
        assert_eq!(aligned_to(1, 8), 1);
        assert_eq!(aligned_to(4, 6), 2);
    }
}
