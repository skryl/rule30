import Rule30.WatchHeadCanalOscillatorCode

/-! The oscillator uses only one fixed column. The first change
to its period is a missing high. A fixed four-cell detector then
reports on the following tick, with no clock input. -/
namespace Rule30.SparseTag.Tide.Beat
open Rotor.Front.Pair.Compass.Queue.Flare
open Cable.Oscillator
open Column.Heartbeat (pulse lost breaks)
set_option maxRecDepth 4500

def missTime (B : Nat) := delay (tempo B)
def cell (B t : Nat) := nose (tempo B) t
def port (B : Nat) (xs : Bits) (n : Nat) := cell B (time xs n)
def reach (B : Nat) := pin (tempo B)+↑(tempo B/2)

variable (B : Nat) (xs : Bits) (n : Nat) (b : Bool) (a : size xs.length n≤B)
include a

theorem location :
    (clock B xs n b a).tap (address xs.length n+1)+↑(time xs n)=port B xs n :=
  (build B xs n b a).location

theorem headValue : run (start B xs n b) (time xs n) (port B xs n)=b :=
  (build B xs n b a).contact.trans (payloadBit xs n b)

theorem released : run (start B xs n b) (tempo B) (pin (tempo B))=b :=
  (build B xs n b a).delivered.trans (payloadBit xs n b)

theorem early (t : Nat) (e : 64*t≤tempo B) (i : Int) (l : i≤reach B) :
    run (start B xs n b) t i=run (Cable.Oscillator.idle (tempo B)) t i := by
  have z := clearance B xs n a
  have w : 0<time xs n := (window xs n).1
  refine agreement _ (sender xs n b).ready (fits B xs n a) t i ?_
  change i≤home (tempo B)+Cable.cut (time xs n) t
  unfold reach at l
  unfold home Cable.cut
  omega

theorem unchanged (t : Nat) (e : t<tempo B) (i : Int) (l : i≤pin (tempo B)) :
    run (start B xs n b) t i=run (Cable.Oscillator.idle (tempo B)) t i :=
  (build B xs n b a).unchanged _ e _ l

theorem fixed (t : Nat) (h : t<missTime B) : run (start B xs n b) t 2=pulse t :=
  (synced B xs n b a).unchanged t h

theorem loss : (∃t,lost (start B xs n b) t) ↔ b=true := by
  rw [(synced B xs n b a).event,released B xs n b a]

theorem exactBreak (t : Nat) : breaks (start B xs n b) t ↔ t=missTime B ∧ b=true := by
  rw [(synced B xs n b a).whenLost,released B xs n b a];rfl

theorem result : Prefix.alarm.eventually (start B xs n b) ↔ b=true := by
  rw [Prefix.hears,(synced B xs n b a).alarm,released B xs n b a]

theorem actualAlarm :
    Prefix.alarm.eventually (clock B xs n b a).x ↔ Reaches (CTS.initial program (raw xs n b)) := by
  rw [actual,result B xs n b a,source]

theorem allTime :
    Column.Heartbeat.intact (start B xs n false) ∧
    (∀t,run (start B xs n false) t 2=pulse t) ∧
    ∀p,0<p → (∀t,run (start B xs n false) (t+p) 2=run (start B xs n false) t 2) → 11≤p :=
  (synced B xs n false a).stable (released B xs n false a)

theorem positive :
    let x := start B xs n true
    (∀t<missTime B,run x t 2=pulse t) ∧ pulse (missTime B)=true ∧
    run x (missTime B) 2=false ∧ breaks x (missTime B) ∧ Rotor.Front.Pair.Compass.Queue.Flare.first x (missTime B+1) :=
  (synced B xs n true a).missing (released B xs n true a)

theorem quiet (t : Nat) (h : t≤missTime B) : ¬Prefix.alarm.fires (run (start B xs n b) t) := by
  cases b
  · exact fun e => Bool.false_ne_true ((result B xs n false a).mp ⟨_,e⟩)
  rw [Prefix.fires]
  exact (positive B xs n a).2.2.2.2.2 _ (by omega)

end Rule30.SparseTag.Tide.Beat
