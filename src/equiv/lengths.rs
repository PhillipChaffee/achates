//! The bound a buffer parameter's length parameter gets: the C side may
//! use that many bytes of the buffer.

use super::{Arg, Conv, Param};

/// For each buffer, that the integer parameter after it is at most the
/// length of its slice: the C side may use that many bytes there. A
/// signed one must also be at least 0: the C side converts it to `size_t`
/// where it counts bytes, so a negative one counts more than any slice
/// holds (`bs_fill_buffer` then copies all it has, past the slice).
/// A buffer with no integer after it has no template.
pub(super) fn lengths(params: &[Param<'_>]) -> Result<Vec<(String, String)>, String> {
    let mut out = Vec::new();
    for (k, p) in params.iter().enumerate() {
        if p.arg != Arg::Buffer {
            continue;
        }
        let n = p.name;
        let len = params
            .get(k + 1)
            .filter(|l| matches!(l.arg, Arg::Scalar(Conv::Fn(_))))
            .ok_or_else(|| {
                format!(
                    "buffer `{n}` (`{}`) without a length parameter after it",
                    p.ir
                )
            })?;
        let l = len.name;
        let (value, bound) = if len.lean.starts_with('I') {
            (
                format!(
                    "0 ≤ Achates.SInt.toInt {l} ∧ Achates.SInt.toInt {l} ≤ (s_{n}.length : Int)"
                ),
                "at least 0 and at most",
            )
        } else {
            (format!("Achates.UInt.toNat {l} ≤ s_{n}.length"), "at most")
        };
        out.push((
            format!("(h_{n}_room : {value})"),
            format!(
                "`{l}` is {bound} the length of `s_{n}`: the C side may use that many bytes at `{n}`"
            ),
        ));
    }
    Ok(out)
}
