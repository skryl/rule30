import Rule30.WatchHeadCanalFerryTide

/-! The same moving ray serves every allowed clock. At the actual
contact both inputs agree strictly below it. The first missing
high occurs at a single time for every positive in the batch. -/
namespace Rule30.SparseTag.Tide.Ferry

open Rotor.Front.Pair.Compass.Queue.Flare
open Column.Heartbeat (pulse lost breaks)
open Cable.Ferry (Below strip T)
open Cable.Oscillator (pin calibrated)
set_option maxRecDepth 4500

def tempo (B : Nat) := T (K B)
def missTime (B : Nat) := Cable.Oscillator.delay (tempo B)

variable (B : Nat) (xs : Bits) (n : Nat) (b : Bool)

theorem actual : (clock B xs n b).x=physical B xs n b := rfl
theorem synced : calibrated (physical B xs n b) (tempo B) := (inlet B xs n b).calibration

variable (a : size xs.length n≤B)
include a

omit a in
theorem room : Duel.budget B<tempo B := by
  unfold tempo T K Cable.Ferry.duration;omega

theorem waiting : Below (sample B xs n b) (Cable.Ferry.strip (K B) (u B xs n)) (point B xs n) := by
  rw [sample,←moment B xs n a]
  exact Cable.Ferry.lowerRow _ _ (inlet B xs n b).feed

theorem common (i : Int) (e : i<point B xs n) :
    sample B xs n true i=sample B xs n false i :=
  (waiting B xs n true a i e).trans (waiting B xs n false a i e).symm

theorem released : run (physical B xs n b) (tempo B) (pin (tempo B))=b := by
  have g := (Cable.Ferry.transfer (waiting B xs n b a) (fits B xs n)).2
  rw [←point,contact B xs n b a,sample,←run_add,←moment B xs n a,Cable.Ferry.fits (fits B xs n)] at g
  exact g

omit a in
theorem fixed (t : Nat) (h : t<missTime B) : run (physical B xs n b) t 2=pulse t :=
  (synced B xs n b).unchanged t h

theorem loss : (∃t,lost (physical B xs n b) t) ↔ b=true := by
  rw [(synced B xs n b).event,released B xs n b a]

theorem exactBreak (t : Nat) : breaks (physical B xs n b) t ↔ t=missTime B ∧ b=true := by
  rw [(synced B xs n b).whenLost,released B xs n b a];rfl

theorem result : Prefix.alarm.eventually (physical B xs n b) ↔ b=true := by
  rw [Prefix.hears,(synced B xs n b).alarm,released B xs n b a]

theorem actualAlarm :
    Prefix.alarm.eventually (clock B xs n b).x ↔ Reaches (CTS.initial program (raw xs n b)) := by
  rw [actual,result B xs n b a,source]

theorem allTime :
    Column.Heartbeat.intact (physical B xs n false) ∧
    (∀t,run (physical B xs n false) t 2=pulse t) ∧
    ∀p,0<p → (∀t,run (physical B xs n false) (t+p) 2=run (physical B xs n false) t 2) → 11≤p :=
  (synced B xs n false).stable (released B xs n false a)

theorem positive :
    let x := physical B xs n true
    (∀t<missTime B,run x t 2=pulse t) ∧ pulse (missTime B)=true ∧
    run x (missTime B) 2=false ∧ breaks x (missTime B) ∧ Rotor.Front.Pair.Compass.Queue.Flare.first x (missTime B+1) :=
  (synced B xs n true).missing (released B xs n true a)

theorem quiet (t : Nat) (h : t≤missTime B) : ¬Prefix.alarm.fires (run (physical B xs n b) t) := by
  cases b
  · exact fun e => Bool.false_ne_true ((result B xs n false a).mp ⟨_,e⟩)
  rw [Prefix.fires]
  exact (positive B xs n a).2.2.2.2.2 _ (by omega)

end Rule30.SparseTag.Tide.Ferry
