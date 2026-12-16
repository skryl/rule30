import Rule30.CopperDartSimulation

/-! An arbitrary-gap two-rank NAND sender. For this fixed source family
the productive option stays silent forever. The receiver never consults a
clock. Installation still targets the particular command K. -/
namespace Rule30.Copper.Dart
open Rotor.Front.Pair.Compass
open Queue.Fast (Clock Top)
open Ruler (frame)
open DoubleTape (Returns)
open Pulse (Word)
open Queue.Flare.Focus.Path (state live plus successor)
open Queue.Binary (age elapsed body)
open Queue.Tower.Sentry.Canal
open Duo (active negative)
open Flag (program detected)
open Fuse (input stage count pass extraSteps stop epoch strobe current record payload)
set_option maxRecDepth 4096
open Repetition
variable (sync : Bool) (n : Nat) (a b : Bool)

theorem exactSignal :
    let s := CTS.initial program (input n a b)
    let x := (encoding sync).row (input n a b)
    (Watched.alarm.eventually x ↔ Halts CTS.next CTS.halted s) ∧
    (Failed (run x) 0 ↔ Halts CTS.next detected s) ∧
    (Failed (run x) 0 ↔ Halts CTS.next CTS.halted s) ∧
    (Failed (run x) 0 ↔ active a b) := by
  refine ⟨((simulation sync).correct (begins sync n a b)).symm,?_⟩
  dsimp only
  rw [installed]
  have z := ((layout sync n b).decision a b).2
  obtain ⟨p,q⟩ := Fuse.outcome n a b
  exact ⟨z.trans q.symm,z.trans p.symm,z⟩

theorem intervening (e : active a b) :
    let c := sender sync n a b
    let x := (encoding sync).row (input n a b)
    let k := count n
    let t := tick sync n b
    let v := date sync n a b
    run x t (c.tap (k+1)+↑t)=a ∧ run x t (c.tap (k+2)+↑t)=(!b) ∧
    emitted sync n a b<time sync n a b (k+1) ∧
    (∃ j, live program (input n a b) j ∧ CTS.halted (current n a b j) ∧
      time sync n a b (k+1)≤time sync n a b j ∧ time sync n a b j<v) ∧
    First x 0 v ∧ Broken (run x) 0 (v+1) := by
  dsimp only
  rw [installed,(ranks sync n a b).1,(ranks sync n a b).2]
  have r := (layout sync n b).reported a b e
  refine ⟨(pins sync n a b).1,(pins sync n a b).2,sourceTime ..,?_,r.1,r.2.2⟩
  obtain ⟨j,v,z⟩ := terminal n a b e
  refine ⟨j,v,z,?_,timely sync n a b j v e⟩
  have l : count n+1≤j := by
    by_cases h : j≤count n
    · exact False.elim (Fuse.alive n a b j h z)
    omega
  rcases Nat.eq_or_lt_of_le l with rfl|g
  · exact Nat.le_refl _
  exact Nat.le_of_lt (rising sync n a b _ _ g v)

theorem diagnostic (u v : Bool) :
    let s := layout sync n b
    let y := s.trial a b u v
    ((∃ t,hit (y t) 0) ↔ active u v) ∧
    (active u v → hit (y (date sync n a b)) 0 ∧ ∀ t<date sync n a b, ¬hit (y t) 0) :=
  ⟨(layout sync n b).diagnostic a b u v,(layout sync n b).onset a b u v⟩

end Rule30.Copper.Dart
