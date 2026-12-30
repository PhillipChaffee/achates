//! A ring buffer a struct points to: `struct stream`'s `buffer`, which
//! `stream_resize_buffer` allocates with `ta_alloc_size` as `buffer_mask +
//! 1` bytes, copies the bytes it keeps into, and frees and replaces. The
//! C side defines the ring's bytes only where it wrote them: those before
//! `buf_end`, as the ring's own positions count them. The port holds a
//! vector of zeros as long and writes the same bytes into it. The
//! relation says of the member what both sides keep
//! (`Equiv.RingField`, `Equiv/Ring.lean`): the bytes before `buf_end`,
//! and a length of `buffer_mask + 1`. `BytesField` would say every byte,
//! which a new ring's undefined bytes break.
//!
//! The table names each such member, the members that hold where its
//! bytes end, its mask and the length a caller asks for, and the function
//! that replaces it: a theorem whose C side may call that function
//! states its memory after by `Equiv.Rebuffered` (`rebuffer.rs`).

use super::structs::{Member, Record, Relation};

/// A ring buffer member, by the names C and the port give its parts.
pub(crate) struct Ring {
    /// The key of the record that holds it (`stream`).
    pub(crate) record: &'static str,
    /// The member that points to the ring (`buffer`).
    pub(crate) member: &'static str,
    /// The member that holds where its defined bytes end (`buf_end`).
    pub(crate) end: &'static str,
    /// The member that holds its length less one (`buffer_mask`).
    pub(crate) mask: &'static str,
    /// The member that holds the length callers ask for
    /// (`requested_buffer_size`), which bounds the ring's.
    pub(crate) ask: &'static str,
    /// The C function that frees the ring and allocates a new one.
    pub(crate) replacer: &'static str,
}

/// The ring buffers of the selections, as mpv's C names them.
pub(crate) const RINGS: [Ring; 1] = [Ring {
    record: "stream",
    member: "buffer",
    end: "buf_end",
    mask: "buffer_mask",
    ask: "requested_buffer_size",
    replacer: "stream_resize_buffer",
}];

/// The module that defines `RingField` and `Rebuffered`, and its file.
pub(crate) const MODULE: (&str, &str) = ("Equiv.Ring", "Equiv/Ring.lean");

/// The predicate the relation says of a ring member; a theorem whose
/// relations use it unfolds it.
pub(crate) const FIELD: &str = "Equiv.RingField";

/// The ring buffer `member` of the record whose key is `key`, if it is
/// one.
pub(crate) fn of(key: &str, member: &str) -> Option<&'static Ring> {
    RINGS.iter().find(|r| r.record == key && r.member == member)
}

/// The fact of the ring member `member` at the Rust field `field` of type
/// `rty`, with the struct's Rust `fields`, and the region it points to
/// (its byte and length); or why the member is left out.
pub(crate) fn fact(
    ring: &Ring,
    member: &Member,
    field: &str,
    rty: &str,
    fields: &[(String, String)],
) -> Result<(String, (u64, String)), String> {
    if !member.ty.ends_with("ptr<unsigned char:u8>") || rty != "alloc.vec.Vec Std.U8" {
        return Err(format!("ring `{}` ↔ `{rty}`", member.ty));
    }
    let u32_field = |name: &str| {
        fields
            .iter()
            .find(|(n, t)| (n == name || *n == format!("{name}_")) && t == "Std.U32")
            .map(|(n, _)| n.clone())
            .ok_or_else(|| format!("no `u32` field `{name}` for the ring's end and mask"))
    };
    let (end, mask) = (u32_field(ring.end)?, u32_field(ring.mask)?);
    let o = member.byte;
    Ok((
        format!("{FIELD} m p {o} v.{field}.val v.{end}.val v.{mask}.val"),
        (o, format!("v.{field}.val.length")),
    ))
}

/// For a record with a ring, that each other region a member points to
/// (at its byte, of its length) shares no byte with the ring
/// (`Equiv.RingApart`): `ta_free` of the ring, when it is replaced, ends
/// no other member's bytes. mpv allocates each member on its own.
pub(crate) fn aparts(record: &Record, regions: &[(u64, String)]) -> Vec<String> {
    let key = record.key();
    let Some(ring) = record.members.iter().find(|m| of(&key, &m.name).is_some()) else {
        return Vec::new();
    };
    let Some((ro, rlen)) = regions.iter().find(|(o, _)| *o == ring.byte) else {
        return Vec::new();
    };
    regions
        .iter()
        .filter(|(o, _)| *o != *ro)
        .map(|(o, len)| format!("Equiv.RingApart m p {o} {len} {ro} {rlen}"))
        .collect()
}

/// The modules the module of the relations imports: the struct tier's,
/// the port's library, and the ring's where a relation has a ring.
pub(crate) fn imports(relations: &[Relation], library: &str) -> Vec<String> {
    let mut out = vec!["Equiv.Struct".to_owned(), library.to_owned()];
    if relations.iter().any(|r| r.text.contains(FIELD)) {
        out.push(MODULE.0.to_owned());
    }
    out
}

/// The member predicate a step must unfold to open a relation whose text
/// is `text`: `RingField` where the relation relates a ring.
pub(crate) fn unfold(text: &str) -> Option<String> {
    text.contains(FIELD).then(|| FIELD.to_owned())
}

#[cfg(test)]
#[expect(
    clippy::expect_used,
    reason = "a test that meets a surprise should fail there"
)]
mod tests {
    use super::*;

    fn member(ty: &str) -> Member {
        Member {
            name: "buffer".to_owned(),
            ty: ty.to_owned(),
            byte: 216,
            bits: None,
        }
    }

    fn fields() -> Vec<(String, String)> {
        [("buf_end", "Std.U32"), ("buffer_mask", "Std.U32")]
            .iter()
            .map(|(n, t)| ((*n).to_owned(), (*t).to_owned()))
            .collect()
    }

    #[test]
    fn a_ring_relates_its_bytes_before_the_end_and_its_mask() {
        let ring = of("stream", "buffer").expect("the stream's ring");
        let (text, region) = fact(
            ring,
            &member("ptr<unsigned char:u8>"),
            "buffer",
            "alloc.vec.Vec Std.U8",
            &fields(),
        )
        .expect("a ring fact");
        assert_eq!(
            text,
            "Equiv.RingField m p 216 v.buffer.val v.buf_end.val v.buffer_mask.val"
        );
        assert_eq!(region, (216, "v.buffer.val.length".to_owned()));
    }

    #[test]
    fn a_ring_needs_bytes_and_u32_ends() {
        let ring = of("stream", "buffer").expect("the stream's ring");
        let bytes = "alloc.vec.Vec Std.U8";
        assert!(fact(ring, &member("ptr<char:i8>"), "buffer", bytes, &fields()).is_err());
        let narrow = vec![("buf_end".to_owned(), "Std.U16".to_owned())];
        let why = fact(
            ring,
            &member("ptr<unsigned char:u8>"),
            "buffer",
            bytes,
            &narrow,
        )
        .expect_err("no u32 end");
        assert!(why.contains("buf_end"), "{why}");
        assert!(of("stream", "url").is_none());
        assert!(of("priv_stream_bstr", "buffer").is_none());
    }

    #[test]
    fn each_other_region_is_apart_from_the_ring() {
        let record = |name: &str| Record {
            tag: "stream".to_owned(),
            size: 224,
            align: 8,
            members: vec![Member {
                name: name.to_owned(),
                ..member("ptr<unsigned char:u8>")
            }],
            owner: None,
        };
        let regions = [
            (88, "(v.url.val.length + 1)".to_owned()),
            (216, "v.buffer.val.length".to_owned()),
        ];
        assert_eq!(
            aparts(&record("buffer"), &regions),
            ["Equiv.RingApart m p 88 (v.url.val.length + 1) 216 v.buffer.val.length"]
        );
        assert!(aparts(&record("data"), &regions).is_empty());
        assert!(aparts(&record("buffer"), &regions[..1]).is_empty());
    }

    #[test]
    fn only_a_module_with_a_ring_imports_the_rings_module() {
        let rel = |text: &str| Relation {
            name: "Rel_x".to_owned(),
            apart: "Apart_x".to_owned(),
            own: None,
            text: text.to_owned(),
            maps: std::collections::BTreeMap::new(),
            size: 8,
        };
        let plain = imports(&[rel("Equiv.BytesField m p 0 v.b.val")], "Lib");
        assert_eq!(plain, ["Equiv.Struct", "Lib"]);
        let ringed = imports(
            &[rel("Equiv.RingField m p 0 v.b.val v.e.val v.k.val")],
            "Lib",
        );
        assert_eq!(ringed, ["Equiv.Struct", "Lib", "Equiv.Ring"]);
    }

    #[test]
    fn a_step_opens_the_ring_only_of_a_relation_with_one() {
        let ringed = "Equiv.FieldIs m p 0 Achates.U32 ⟨v.e.bv⟩ ∧\n  \
                      Equiv.RingField m p 8 v.b.val v.e.val v.k.val";
        assert_eq!(unfold(ringed).as_deref(), Some("Equiv.RingField"));
        assert_eq!(unfold("Equiv.BytesField m p 8 v.b.val"), None);
    }
}
