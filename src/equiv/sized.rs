//! The template for a `const void *` and the `size_t` after it that
//! together pass some bytes: `mp_save_to_file(const char *filepath, const
//! void *data, size_t size)`, against a port that takes one slice.
//!
//! The pointer may be NULL where there are no bytes, as mpv's callers pass
//! an empty `bstr` (`Equiv.BytesAt`, `Equiv/BytesAt.lean`); the count is
//! the length of the slice, and no parameter of the port's.

use super::{Arg, Param};

/// The module of `Equiv.BytesAt`, and its file.
pub(crate) const MODULE: (&str, &str) = ("Equiv.BytesAt", "Equiv/BytesAt.lean");

/// The predicate a statement of this kind names.
pub(crate) const PREDICATE: &str = "Equiv.BytesAt ";

/// Of the C parameters `named` (names and C types), the count of the bytes
/// at the pointer before it, by its index, where the C side has one
/// parameter more than the port and that is the only such count.
pub(super) fn outputs<'a>(
    named: &[(&'a str, &'a str)],
    extra: usize,
) -> Option<Vec<(usize, Arg<'a>)>> {
    if extra != 1 {
        return None;
    }
    let mut counts = named.windows(2).enumerate().filter_map(|(k, w)| match w {
        [(data, "ptr<const void>"), (_, "unsigned long:u64")] => Some((k + 1, Arg::Count(data))),
        _ => None,
    });
    let found = counts.next()?;
    counts.next().is_none().then(|| vec![found])
}

/// The parameters with each buffer whose count follows as the bytes that
/// may be at NULL.
pub(super) fn pair(params: &mut [Param<'_>]) {
    for k in 1..params.len() {
        if matches!(params.get(k), Some(p) if matches!(p.arg, Arg::Count(_)))
            && let Some(data) = params.get_mut(k - 1)
        {
            data.arg = Arg::Bytes;
        }
    }
}

/// The binders of such a parameter, the Rust argument it gives, its kind
/// and its hypothesis in words ([`super::param_text`]).
pub(super) fn param_text(p: &Param<'_>) -> (String, String, &'static str, Option<String>) {
    let (n, ir) = (p.name, p.ir);
    if let Arg::Count(data) = p.arg {
        return (
            format!("({n} : Achates.U64) (h_{n} : Achates.UInt.toNat {n} = s_{data}.length)"),
            String::new(),
            "count of bytes",
            Some(format!("`{n}` is the length of `s_{data}`")),
        );
    }
    (
        format!(
            "({n} : Achates.Ptr) (s_{n} : Aeneas.Std.Slice Aeneas.Std.U8) \
             (h_{n} : {PREDICATE}m {n} s_{n}.val)"
        ),
        format!("s_{n}"),
        "buffer that may be NULL",
        Some(format!(
            "`{n}` (`{ir}`) points to live memory holding the bytes of `s_{n}`, each of them \
             written, or is NULL and there are none"
        )),
    )
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn one_count_after_a_pointer_to_bytes_is_the_ports_length() {
        let save = [
            ("filepath", "ptr<const char:i8>"),
            ("data", "ptr<const void>"),
            ("size", "unsigned long:u64"),
        ];
        assert_eq!(outputs(&save, 1), Some(vec![(2, Arg::Count("data"))]));
        // The port takes the count as well.
        assert_eq!(outputs(&save, 0), None);
        // The C side may write the bytes, or two pointers have counts.
        assert_eq!(outputs(&[("p", "ptr<void>"), save[2]], 1), None);
        assert_eq!(outputs(&[save[1], save[2], save[1], save[2]], 1), None);
    }

    #[test]
    fn the_bytes_may_be_at_null() {
        let param = |name, ir, arg| Param {
            name,
            lean: "",
            ir,
            rust: "",
            arg,
            backend: None,
        };
        let mut params = [
            param("data", "ptr<const void>", Arg::Buffer),
            param("size", "unsigned long:u64", Arg::Count("data")),
        ];
        pair(&mut params);
        let [data, size] = params.map(|p| param_text(&p).0);
        assert_eq!(
            data,
            "(data : Achates.Ptr) (s_data : Aeneas.Std.Slice Aeneas.Std.U8) \
             (h_data : Equiv.BytesAt m data s_data.val)"
        );
        assert_eq!(
            size,
            "(size : Achates.U64) (h_size : Achates.UInt.toNat size = s_data.length)"
        );
    }
}
