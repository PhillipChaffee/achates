//! A `void *` parameter that the port types as one of the selection's
//! structs.

use super::{Arg, StructArgs};

/// The C side's pointer to the one C struct related to the port's type
/// `rust`, where the C parameter is a `void *`: `interrupt_cb(void *ctx)`
/// takes the `struct stream *` that `stream_lavf.c` handed the demuxer
/// library, against the port's `&Stream`. None where no struct, or more
/// than one, is related to that type.
pub(super) fn arg<'a>(
    c_lean: &str,
    ir: &str,
    rust: &str,
    structs: &'a StructArgs,
) -> Option<Arg<'a>> {
    if c_lean != "Ptr" || !matches!(ir, "ptr<void>" | "ptr<const void>") {
        return None;
    }
    let mut found = structs
        .relations
        .iter()
        .filter(|((_, r), _)| r == rust)
        .map(|(_, a)| a.as_ref().ok());
    match (found.next(), found.next()) {
        (Some(Some(a)), None) => Some(Arg::Struct(a)),
        _ => None,
    }
}
