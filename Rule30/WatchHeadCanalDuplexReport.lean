import Rule30.WatchHeadCanalDuplexTide

/-! The same moving ray serves every allowed clock. At the actual
contact both inputs agree strictly below it. The first missing
high occurs at a single time for every positive in the batch. -/
namespace Rule30.SparseTag.Tide.Duplex

open Rotor.Front.Pair.Compass.Queue.Flare
open Column.Heartbeat (pulse lost breaks)
open Cable.Ferry (Below)
open Cable.Duplex (T ticks lag valid)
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
  unfold tempo T K;omega

theorem waiting : Below (sample B xs n b)
    (Cable.Duplex.layout (K B) (u B xs n) (checks B xs n)) (point B xs n) := by
  rw [sample,←moment B xs n a]
  exact Cable.Duplex.lower _ _ _ (inlet B xs n b).feed

theorem common (i : Int) (e : i<point B xs n) :
    sample B xs n true i=sample B xs n false i :=
  (waiting B xs n true a i e).trans (waiting B xs n false a i e).symm

theorem arbitrary (ys zs : Bits) :
    let q := device B xs n (entry xs n b) ys zs
    run q.physical (tempo B) (pin (tempo B))=(b && valid (tests B xs n ys zs)) := by
  let q := device B xs n (entry xs n b) ys zs
  have e : run q.physical (u B xs n) (point B xs n)=b :=
    (q.contact (u:=age xs n) (moment B xs n a)).trans (phase xs n b)
  have l := fits B xs n ys zs
  have f := (Cable.Duplex.pass l (Cable.Duplex.lower _ _ _ q.feed)).2
  change run (run q.physical (u B xs n)) _ _=
    (run q.physical (u B xs n) (point B xs n) && _) at f
  rw [←run_add,Cable.Duplex.timeline l,e] at f
  exact f

theorem released : run (physical B xs n b) (tempo B) (pin (tempo B))=b := by
  have h := arbitrary B xs n b a xs xs
  dsimp only [tests] at h
  rw [Cable.Duplex.matched,Bool.and_true] at h
  exact h

theorem equality (ys zs : Bits) (e : ys.length=zs.length) (l : ys.length≤count B xs n) :
    let q := device B xs n (entry xs n b) ys zs
    (∃t,lost q.physical t) ↔ b=true ∧ ys=zs := by
  let q := device B xs n (entry xs n b) ys zs
  have g := q.calibration.event
  have f := arbitrary B xs n b a ys zs
  change run q.physical (T q.K) (pin (T q.K))=(b && valid (tests B xs n ys zs)) at f
  rw [f,Bool.and_eq_true,tests,Cable.Duplex.exact _ _ _ e l] at g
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

end Rule30.SparseTag.Tide.Duplex
