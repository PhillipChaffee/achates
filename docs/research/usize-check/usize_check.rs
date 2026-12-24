//! That the port's `usize` has 64 bits on the target, as `size_t` has: the
//! other half of `usize_check.c`, which says what the check is for and how
//! to build and run both.

#[cfg(not(plant))]
const WIDTH: u32 = 64;
#[cfg(plant)]
const WIDTH: u32 = 32;

const _: () = assert!(
    usize::BITS == WIDTH,
    "usize has another width than the check expects"
);

fn main() {
    println!("usize: {} bits, largest {}", usize::BITS, usize::MAX);
}
