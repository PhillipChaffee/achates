import Equiv.CookieLine
import Equiv.SimInto

/-! # The steps of `cookies.c` in a world that goes on -/

namespace Equiv
open Achates Cookies
open Aeneas.Std (Slice)

/-- `Sim.cookie_col`, which keeps what is known of the world. -/
theorem Sim.cookie_col_w {α γ H : Type} {P : α → Mem → Aeneas.Std.Result γ → Prop} {k : Nat → Unit → Achates.M α}
    {sees : Nat → H → Prop} {h : H} {M : Mem} {par : Option Nat} {m : Mem} {n d : Nat} {p : Ptr} {l : List Cookie} {fr : List Slot}
    {r : Aeneas.Std.Result γ} {cc : Nat} {ts : List (Nat × Cookies.Text)} {data s : Slice Aeneas.Std.U8}
    (hS : St (Cookies.Making par m n d data.val p l cc ts none) m.blocks.size fr M) (hn : fr.length = n)
    {cd : Nat → Ptr → Ptr → Achates.M Ptr} (hd : Cookies.DupSpec cd) {i : Nat} (hi : i ≤ data.length)
    (hs : s.val = data.val.drop i) (hsm : data.length < allocBound) {t : Cookies.Text}
    (ht : rmpv_stream.cookies.col_dup s = .ok t) (o : Nat)
    (hdup : ∀ f, Dups (cd f (.obj cc 0) (.obj d (i : Int))))
    (hm : FuelMono fun f => cd f (.obj cc 0) (.obj d (i : Int)))
    (ho : o + 8 ≤ 48) (ha : o % 8 = 0) (hts : ∀ o' ∈ ts.map (·.1), o' + 8 ≤ o ∨ o + 8 ≤ o')
    (hk : ∀ M', St (Cookies.Making par m n d data.val p l cc ((o, t) :: ts) none) m.blocks.size fr M' → sees M'.world h →
      Sim P (fun f => k f ()) M' r)
    (hw : sees M.world h := by world)
    (hc : ∀ f, LeavesSeen sees (cd f (.obj cc 0) (.obj d (i : Int))) := by intro _; keeps) :
    Sim P (fun f => cd f (.obj cc 0) (.obj d (i : Int)) >>= fun x =>
      Mem.store (.obj cc ((o : Nat) : Int)) x >>= k f) M r := by
  refine Sim.carry_to (h := h) (x := fun f => cd f (.obj cc 0) (.obj d (i : Int)) >>= Mem.store (.obj cc ((o : Nat) : Int)))
    (fun f => (bind_assoc _ _ _).symm) (fun f => (bind_assoc _ _ _).symm) hw
    (fun f h => .bind (hc f h) fun x => ((by inward : Inward _) : Inward (Mem.store (.obj cc ((o : Nat) : Int)) x)).keeps h)
    (Sim.cookie_col (k := fun f u => test (fun M => sees M.world h) >>= fun _ => k f u) hS hn hd hi hs hsm ht o hdup hm ho ha hts
      fun M' h1 => Sim.tested fun h2 => hk M' h1 h2)

end Equiv
