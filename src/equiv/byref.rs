//! The template for a C parameter that points to an integer the port takes
//! by value and gives back: `uint64_t *x` and a `u64` given back. The
//! integer is a member at offset 0 (`FieldIs`), which the struct tier
//! reads and writes as it does a struct's member.

use super::{Arg, Param};

/// What a writable pointer `ir` points to: `ir` is `ptr<T>` with `T` not
/// `const`. A `const` on the pointer itself (`uint64_t *const x`) does not
/// keep the callee from writing what it points to.
fn pointee(ir: &str) -> Option<&str> {
    let ir = ir.strip_prefix("const ").unwrap_or(ir);
    let inner = ir.strip_prefix("ptr<")?.strip_suffix('>')?;
    (!inner.starts_with("const ")).then_some(inner)
}

/// The Achates type of the integer a writable pointer `ir` points to, where
/// the port takes that integer as `rust`: `ptr<unsigned long:u64>` and
/// `Std.U64` give `U64`.
fn scalar(ir: &str, rust: &str) -> Option<&'static str> {
    let (_, bits) = pointee(ir)?.rsplit_once(':')?;
    let ty = match bits {
        "u8" => "U8",
        "u16" => "U16",
        "u32" => "U32",
        "u64" => "U64",
        "i8" => "I8",
        "i16" => "I16",
        "i32" => "I32",
        "i64" => "I64",
        _ => return None,
    };
    (rust.strip_prefix("Std.") == Some(ty)).then_some(ty)
}

/// The bytes of an integer of the Achates type `ty`.
pub(super) fn size(ty: &str) -> u32 {
    match ty {
        "U8" | "I8" => 1,
        "U16" | "I16" => 2,
        "U32" | "I32" => 4,
        _ => 8,
    }
}

/// The kind of the C parameter `ir` (Lean type `c_lean`) that the port
/// takes as `rust`, if it points to that integer.
pub(super) fn arg(c_lean: &str, ir: &str, rust: &str) -> Option<Arg<'static>> {
    if c_lean != "Ptr" {
        return None;
    }
    scalar(ir, rust).map(Arg::ScalarRef)
}

/// The Rust type a parameter of this kind comes back as: the integer's.
pub(super) fn back_type<'a>(p: &Param<'a>) -> Option<&'a str> {
    matches!(p.arg, Arg::ScalarRef(_)).then_some(p.rust)
}

/// Fails when the parameters given back (`back`, their indices) leave out
/// an integer the C side may write: a statement would lose that write.
pub(super) fn check_given_back(params: &[Param<'_>], back: &[usize]) -> Result<(), String> {
    let lost = params
        .iter()
        .enumerate()
        .find(|(k, p)| back_type(p).is_some() && !back.contains(k));
    match lost {
        Some((_, p)) => Err(format!(
            "output through a pointer: the port does not give `{}` (`{}`) back",
            p.name, p.ir
        )),
        None => Ok(()),
    }
}

/// The binders of a parameter that points to an integer of type `ty`, the
/// Rust argument it gives, the kind of its argument for the shape, and the
/// hypothesis it adds, in words.
pub(super) fn param_text(
    p: &Param<'_>,
    ty: &str,
) -> (String, String, &'static str, Option<String>) {
    let (n, ir) = (p.name, p.ir);
    (
        format!(
            "({n} : Achates.Ptr) (v_{n} : Aeneas.{}) (h_{n} : Equiv.FieldIs m {n} 0 Achates.{ty} ⟨v_{n}.bv⟩)",
            p.rust
        ),
        format!("v_{n}"),
        "scalar pointer",
        Some(format!(
            "`{n}` (`{ir}`) points to an integer that holds `v_{n}`"
        )),
    )
}

/// For a parameter that points to an integer of type `ty`, given back as
/// `yk`: the region the C side may write, and what it holds after the
/// call.
pub(super) fn back_text(p: &Param<'_>, ty: &str, yk: &str) -> (String, String) {
    let n = p.name;
    (
        format!("({n}, {})", size(ty)),
        format!("Equiv.FieldIs m' {n} 0 Achates.{ty} ⟨{yk}.bv⟩"),
    )
}

#[cfg(test)]
#[path = "byref_tests.rs"]
mod tests;
