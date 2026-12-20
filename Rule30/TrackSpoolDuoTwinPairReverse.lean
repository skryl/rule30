import Rule30.TrackSpoolDuoTwinPairCut
import Rule30.TrackSpoolDuoTwinPairExample

/-! At equal size, one stored bit changes the result of the
second decrement. The fixed physical detector has opposite
behavior under the single-site intervention. -/
namespace Rule30.TrackSpool.Duo.Twins.Pair.Example
open DoubleRelay.Bobbin Track
open LampStop
open HiddenTile.Register (detector)
set_option Elab.async false
set_option maxHeartbeats 500000

theorem original {x : Nat} (y : Nat) (l : 0<x) :
    pairValue program (start x y)=⟨false,decide (x=1)⟩ := by
  obtain ⟨r,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt l)
  change Quad.Q.mk false (decide (r=0))=_
  simp

theorem opposite {x : Nat} (y : Nat) (l : 0<x) :
    stop program (start x y).pc (changed (pairValue program (start x y)))=true ↔ x≠1 := by
  rw [original y l]
  by_cases h : x=1
  · rw [decide_eq_true h]
    exact iff_of_false (show false≠true by decide) (fun e => e h)
  rw [decide_eq_false h]
  exact iff_of_true rfl h

theorem reverse {x y m : Nat} (h : 2^x+2^y≤m) (l : 0<x) :
    let z := row x y m
    let V := altered z m m
    stored z m m=decide (x=1) ∧
    (∀j,V (Bank.High.tick m) j≠Rule30.run z (Bank.High.tick m) j ↔
      j=Bank.High.site (2*m+1) (m+1)) ∧
    (∀t,detector.fires (Rule30.run z t) ↔ t=Bank.date (2*m+1) ∧ x=1) ∧
    (∀t,detector.fires (V t) ↔ t=Bank.date (2*m+1) ∧ x≠1) := by
  have k : tested program (start x y)=false := decide_eq_false (Nat.ne_of_gt l)
  have a := cause program (start x y) (x:=row x y m)
    (installed program _ _ _) (fit x y m) (fit x y m) (live x y) k
  dsimp only [count] at a
  rw [length h,show m+1+m=2*m+1 by omega] at a
  refine ⟨?_,a.2.1,?_,?_⟩
  · refine a.1.trans ?_
    change (true && true && decide (x-1=0))=decide (x=1)
    simp
    omega
  · intro t
    rw [physical h,halts]
  intro t
  rw [a.2.2.2.2 t,opposite y l]

end Rule30.TrackSpool.Duo.Twins.Pair.Example
