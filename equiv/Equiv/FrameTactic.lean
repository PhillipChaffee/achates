import Equiv.FrameSteps
/-!
The steps of a function's body over a frame of locals
(`Equiv/FrameSteps.lean`), each on the C side's next operation, with the
memory's fact named `hU` (`Unchanged (framed m fr) m'`):

* `frame_ok`: that an access to a local or to the caller's memory is in
  bounds;
* `frame_load`, `frame_loadAgg`: a load of a scalar or of a struct from
  a local, which reads the value last stored;
* `frame_store`: a store into a local, which replaces the local's bytes
  in `hU`;
* `frame_add`, `frame_diff`: a pointer moved within a local, and the
  distance of two pointers into one;
* `c_op v h`: an arithmetic step that can only fail undefined, its value
  named `v` and the equation that gives it `h`.
-/

macro "frame_ok" : tactic => `(tactic| (
  simp (config := { decide := true }) (disch := (simp; try omega)) only [Equiv.AccessOk,
    Equiv.AddOk, Equiv.framed_get, true_or,
    Equiv.localBlk, Nat.lt_irrefl, Nat.add_sub_cancel_left, Nat.sub_self, ↓reduceIte,
    Equiv.frame_add_lt, List.getElem?_cons_zero, List.getElem?_cons_succ,
    Array.size_replicate, Equiv.Loop.size_write, Equiv.fillBytes_size, Equiv.Loop.size_encode_uint,
    Equiv.Loop.size_encode_sint, Equiv.Loop.size_encode_ptr, Nat.reduceDiv, true_and, and_true,
    Int.reduceAdd]
  try omega))

macro "frame_load" : tactic => `(tactic| (
  try simp only [bind_assoc, StateT.run_bind]
  rw [Equiv.Loop.u_load ‹_› (by frame_ok)]
  simp only [Equiv.framed_blockOf_get, Equiv.frame_add_lt, Nat.lt_irrefl, ↓reduceIte,
    Nat.add_sub_cancel_left, Nat.sub_self, List.getElem?_cons_zero, List.getElem?_cons_succ,
    Option.getD_some, Int.toNat_zero, Nat.zero_add, Equiv.extract_encode_uint,
    Equiv.extract_encode_sint, Equiv.decode_encode_u8, Equiv.decode_encode_i32,
    Equiv.except_bind_ok]))

macro "frame_add" : tactic => `(tactic| (
  try simp only [bind_assoc, StateT.run_bind]
  rw [Equiv.Loop.u_add ‹_› (by frame_ok)]
  simp only [Equiv.except_bind_ok, Int.zero_add, Int.one_mul, Int.mul_one, Nat.cast_one,
    Nat.cast_ofNat, Int.reduceMul, Int.reduceAdd]))

open Lean in
/-- A store into a local of the frame, by `framed_store`: the new memory's
fact replaces the old one, named `hU` as it was. -/
macro "frame_store" : tactic => do
  let hU := mkIdent `hU
  `(tactic| (
    try simp only [bind_assoc, StateT.run_bind, Equiv.Loop.store_uint, Equiv.Loop.store_sint,
      Equiv.Loop.store_ptr]
    first
      | refine Equiv.framed_store $hU (by simp) (by frame_ok) (fun _ $hU => ?_)
      | refine Equiv.framed_store_pass $hU (by simp) (by frame_ok) (fun _ $hU => ?_)
    try simp only [Int.toNat_natCast, Nat.sub_self, Nat.add_sub_cancel_left, List.modify_zero_cons, List.modify_succ_cons,
      Equiv.localBlk, Int.toNat_zero, Equiv.write_replicate_undef, Equiv.encode_i8,
      Equiv.Loop.write_all, Equiv.Loop.size_encode_uint, Equiv.Loop.size_encode_sint,
      Equiv.Loop.size_encode_ptr, Array.size_replicate, Nat.reduceDiv,
      Equiv.write_fill_first, Int.reduceToNat] at $hU:ident
    try simp only []))

macro "frame_diff" : tactic => `(tactic| (
  try simp only [bind_assoc, StateT.run_bind]
  rw [Equiv.framed_diff ‹_› (by frame_ok) (by omega) (by omega)]
  simp only [Equiv.except_bind_ok, Int.sub_zero]))

macro "frame_loadAgg" : tactic => `(tactic| (
  try simp only [bind_assoc, StateT.run_bind]
  rw [Equiv.Loop.u_loadAgg ‹_› (by frame_ok)]
  simp only [Equiv.framed_blockOf_get, Equiv.frame_add_lt, Nat.lt_irrefl, ↓reduceIte,
    Nat.add_sub_cancel_left, Nat.sub_self, List.getElem?_cons_zero, List.getElem?_cons_succ,
    Option.getD_some, Int.toNat_zero, Nat.zero_add, Equiv.except_bind_ok]
  rw [Equiv.extract_all _ _ (by simp only [Equiv.Loop.size_write, Array.size_replicate])]))

/-- A C step that can only fail undefined (`liftM` of an arithmetic step):
names its value `v` and the equation that gives it `h`. -/
macro "c_op" v:ident h:ident : tactic => `(tactic| (
  try simp only [bind_assoc, StateT.run_bind]
  try dsimp only
  first
    | refine Equiv.agree_lift (fun e he => ?err) (fun $v $h => ?_)
    | refine Equiv.pass_lift (fun e he => ?err) (fun $v $h => ?_)
  case err =>
    first
      | exact Equiv.op_err.1 _ _ he
      | exact Equiv.op_err.2.1 _ _ he
      | exact Equiv.op_err.2.2.1 _ _ he
      | exact Equiv.op_err.2.2.2.1 _ _ he
      | exact Equiv.op_err.2.2.2.2.1 _ _ he
      | exact Equiv.op_err.2.2.2.2.2 _ _ he))

