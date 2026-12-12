import Equiv.Ring
import Equiv.RingSteps
/-!
# A function that may replace a ring buffer

`stream_resize_buffer` allocates a new ring under the stream with
`ta_alloc_size`, copies the bytes it keeps into it, frees the old ring
with `ta_free` and points the stream at the new one. A theorem whose C
side may call it states its memory after by `Rebuffered` (`Equiv.Ring`),
and imports this module.

The struct tier's closer here (`rebuffered_frame`, a `struct_close`)
takes a path on which the function replaced no ring: there the memory
after is `UnchangedIn` the regions written, which asks more than
`Rebuffered` (`rebuffered_of_unchangedIn`). The steps of a path through
`ta_alloc_size` and `ta_free` are in `Equiv.RingSteps`; that path has no
closer yet.
-/

namespace Equiv
open Achates

/-- `Rebuffered m m' ds rs` where the function wrote the regions `rs`
and the blocks it pushed only, as `unchanged_wr` and `unchanged_frame`
show `UnchangedIn m m' rs`. -/
macro "rebuffered_frame" : tactic => `(tactic| (
  goal_is [Equiv.Rebuffered]
  refine Equiv.rebuffered_of_unchangedIn _ ?_
  first | unchanged_wr | unchanged_frame))

end Equiv

macro_rules | `(tactic| struct_close) => `(tactic| rebuffered_frame)
