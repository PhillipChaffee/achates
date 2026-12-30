//! Members of records, by where clang put them, and bit-fields: a read
//! takes the field's bits out of the bytes that hold it, and a write
//! changes those bits and no others.

use super::{FnEmitter, K, Lv, QualType};
use crate::emit::layout::FieldAt;
use crate::emit::names::int_ns;

impl FnEmitter<'_> {
    /// Where the member `field` of the record type `rec` sits.
    pub(crate) fn field_at(&mut self, rec: &QualType, field: &str, fty: &QualType) -> FieldAt {
        let Some(key) = self.record_of(rec) else {
            return FieldAt::Bytes(0);
        };
        let at = self.u.tu.records.get(&key).and_then(|d| {
            let i = d.fields.as_ref()?.iter().position(|f| {
                // An anonymous member has no name; its type identifies it.
                f.name == field && (!field.is_empty() || f.ty.ty == fty.ty)
            })?;
            Some(self.u.lay.field_at(d, i))
        });
        match at {
            Some(Ok(at)) => at,
            Some(Err(e)) => {
                self.refuse(format!("member `{field}` of {rec}: {e}"));
                FieldAt::Bytes(0)
            }
            None => {
                self.refuse(format!("member `{field}` of {rec}: no layout from clang"));
                FieldAt::Bytes(0)
            }
        }
    }

    /// Offset in bytes of a member that is not a bit-field.
    pub(crate) fn field_offset(&mut self, rec: &QualType, field: &str, fty: &QualType) -> u64 {
        match self.field_at(rec, field, fty) {
            FieldAt::Bytes(off) => off,
            FieldAt::Bits { .. } => {
                self.refuse(format!(
                    "bit-field `{field}` of {rec} read from a record that is a value"
                ));
                0
            }
        }
    }

    /// The member at `at` of the record at `ptr + off`.
    pub(crate) const fn member_lv(ptr: String, off: u64, at: FieldAt) -> Lv {
        match at {
            FieldAt::Bytes(o) => Lv::Mem(ptr, off + o),
            FieldAt::Bits { byte, shift, width } => Lv::Bits {
                ptr,
                off: off + byte,
                shift,
                width,
            },
        }
    }

    /// The value of type `t` a bit-field of `width` bits holds, given its
    /// bits as the natural number `n`.
    fn bits_value(&mut self, n: &str, width: u64, t: &QualType) -> String {
        match self.kind(t) {
            K::Bool if width == 1 => format!("({n} != 0)"),
            K::Bool => self.refuse("_Bool bit-field wider than one bit"),
            K::Int(i) if i.signed => {
                format!("(SInt.ofInt {} (Mem.signedBits {width} {n}))", i.bits)
            }
            K::Int(i) => format!("(UInt.ofNat {} {n})", i.bits),
            _ => self.refuse(format!("bit-field of type {t}")),
        }
    }

    pub(crate) fn load_bits(&mut self, lv: Lv, t: &QualType) -> String {
        let Lv::Bits {
            ptr,
            off,
            shift,
            width,
        } = lv
        else {
            return self.refuse("not a bit-field (Achates bug)");
        };
        let p = self.at(&ptr, off);
        let n = self.bind("Nat", &format!("Mem.loadBits {p} {shift} {width}"));
        self.bits_value(&n, width, t)
    }

    /// The action that stores `v`, of type `t`, to a bit-field, converted
    /// to the field's width the way clang converts it (modulo two to the
    /// width); its result is the field's bits afterwards.
    fn store_bits_action(&mut self, lv: Lv, t: &QualType, v: &str) -> (String, u64) {
        let Lv::Bits {
            ptr,
            off,
            shift,
            width,
        } = lv
        else {
            return (self.refuse("not a bit-field (Achates bug)"), 0);
        };
        let nat = match self.kind(t) {
            K::Bool => format!("(if {v} then 1 else 0)"),
            K::Int(i) if i.signed => format!("(UInt.toNat (SInt.toU {} {v}))", i.bits),
            K::Int(i) => format!("({}.toNat {v})", int_ns(i)),
            _ => self.refuse(format!("bit-field of type {t}")),
        };
        let p = self.at(&ptr, off);
        (format!("Mem.storeBits {p} {shift} {width} {nat}"), width)
    }

    /// Stores `v` to a bit-field and gives the value the field then holds.
    pub(crate) fn store_bits(&mut self, lv: Lv, t: &QualType, v: &str) -> String {
        let (action, width) = self.store_bits_action(lv, t, v);
        let n = self.bind("Nat", &action);
        self.bits_value(&n, width, t)
    }

    /// Stores `v` to a bit-field, as an initialiser does.
    pub(crate) fn init_bits(&mut self, lv: Lv, t: &QualType, v: &str) {
        let (action, _) = self.store_bits_action(lv, t, v);
        self.line(format!("let _ ← {action}"));
    }
}
