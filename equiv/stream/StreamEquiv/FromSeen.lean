import StreamEquiv.Proved.close_f
import StreamEquiv.Proved.close_f_seen
import StreamEquiv.Proved.get_safe_protocols
import StreamEquiv.Proved.get_safe_protocols_seen
import StreamEquiv.Proved.stream_get_size
import StreamEquiv.Proved.stream_get_size_seen
import StreamEquiv.Proved.stream_lavf_seek
import StreamEquiv.Proved.stream_lavf_seek_seen
import StreamEquiv.Proved.stream_read_closed
import StreamEquiv.Proved.stream_read_seen_closed

/-!
# The theorems for one answer to one call, from those for a world that goes on

One of each shape of proof: with the relation that always holds
(`Host.Seen.Still`), the theorem for a world that goes on is the function's
own. `WorldGoesOn.lean` has the same of `fill_buffer` and
`stream_read_partial`.
-/

namespace Equiv.StreamGen
open Achates Equiv Aeneas.Std

set_option linter.concreteInstances false

/-- A function on the members of a struct. -/
theorem close_f_of_seen : type_of% @close_f := by
  intro H inst h names m stream v hb c hc ho _ c1
  exact (close_f_seen H inst h Host.Seen.Still names m trivial stream v hb c hc ho
    ((Host.Seen.avioClose_still ..).mpr c1)).imp fun _ _ _ hr => hr.1

/-- A function that makes a list of names. -/
theorem get_safe_protocols_of_seen : type_of% @get_safe_protocols := by
  intro H inst h m hs hp _ c1 _ c2
  exact (get_safe_protocols_seen H inst h Host.Seen.Still m trivial hs hp
    ((Host.Seen.strList_still ..).mpr c1) ((Host.Seen.strList_still ..).mpr c2)).imp fun _ _ _ hr => hr.1

/-- A function on a whole stream, by the step of its backend. -/
theorem stream_lavf_seek_of_seen : type_of% @stream_lavf_seek := by
  intro H inst h names cbs keys K d m hs s v N h1 h2 newpos _ c1
  exact (stream_lavf_seek_seen H inst h Host.Seen.Still names cbs keys K d m trivial hs s v N h1 h2 newpos
    ((Host.Seen.avioSeek_still ..).mpr c1)).imp fun _ _ _ hr => hr.1

/-- The two theorems of `stream_get_size` name the same closure of its cycle. -/
theorem stream_get_size_cyc [Stream.Ext.«long(*)(void*)»] [Stream.Ext.fstat] [Stream.Ext.avio_size]
    [Stream.Ext.«long(*)(struct_stream*)»] : ∀ fuel, stream_get_size_seen.cyc fuel = stream_get_size.cyc fuel
  | 0 => rfl
  | fuel + 1 => by rw [stream_get_size_seen.cyc, stream_get_size.cyc, stream_get_size_cyc fuel]

/-- A function that goes down a chain of streams. -/
theorem stream_get_size_of_seen : type_of% @stream_get_size := by
  intro H inst h names m s v h1 rs h2 h3 _ _ c1 _ c2 _
  have e : stream_get_size_seen.cyc = stream_get_size.cyc := funext stream_get_size_cyc
  have hg := (stream_get_size_seen H inst h Host.Seen.Still names m trivial s v h1 rs h2 h3
    ((Host.Seen.fstat_still ..).mpr c1) ((Host.Seen.avioSize_still ..).mpr c2)).imp fun _ _ _ hr => hr.1
  rw [e] at hg
  exact hg

/-- A closed theorem. -/
theorem stream_read_closed_of_seen : type_of% @stream_read_closed := by
  intro H inst h m wd K d h1 s v N h2 mem total sb h3 h4 h5 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h6
  exact (stream_read_seen_closed H inst h Host.Seen.Still m trivial wd K d h1 s v N h2 mem total sb h3 h4 h5
    (IoHostSeen.still.mpr h6)).imp fun _ _ _ hr => ⟨hr.1.1, hr.2⟩

end Equiv.StreamGen
