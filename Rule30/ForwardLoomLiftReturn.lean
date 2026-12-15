import Rule30.ForwardLoomLiftGeometry

/-! Tie cases pass through two physical sites. A flip of either
one changes whether the alarm will ever occur. -/
namespace Rule30.SparseTag.Lift
open Books (charge)
open ForwardLoom.Balance (Station exchange)
open ForwardLoom.Scale (detector)
open Rotor.Front.Pair.Compass.Bell.Aperture.Digits.Reflect (rank)

variable (q : Nat) (xs : Line) (b : Bool)

def second := (station q xs).ticks+stopAt q xs+612

theorem edge (h : charge xs=0) :
    run (start q xs b) (second q xs) 612=b := by
  rw [second,Nat.add_assoc,run_add,start,stopAt]
  have a := ((station q xs).installed (entry q xs b)).edge rfl
  have g := equal q xs b h
  dsimp only at g
  rw [Bool.eq_iff_iff,a (by rw [←Station.point,←start,g];omega),←Station.point,←start,g]
  cases b <;> simp

theorem returnTime (h : charge xs=0) (u : Nat) :
    detector.fires (run (start q xs b) u) ↔ u=second q xs+612 ∧ b=true := by
  let t := (station q xs).ticks
  by_cases f : u≤t
  · have a : ¬ detector.fires (run (start q xs b) u) :=
      (station q xs).before ((station q xs).source (entry q xs b)) f
    have g : t≤second q xs := by unfold second t;omega
    simp [a,show u≠second q xs+612 by omega]
  have g := equal q xs b h
  dsimp only at g
  have a := ((station q xs).installed (entry q xs b)).late rfl
    (by rw [←Station.point,←start,g];omega) (u-t)
  rw [←Station.point,←start,g,←run_add,
    show (station q xs).ticks+(u-t)=u from Nat.add_sub_of_le (by omega : t≤u)] at a
  rw [a,second,stopAt]
  unfold t at f
  cases b <;> simp <;> omega

theorem exchangeTime (h : charge xs=0) (u : Nat) :
    detector.fires (run (exchange (run (start q xs b) (second q xs))) u) ↔
      u=612 ∧ b=false := by
  rw [second,Nat.add_assoc,run_add,start,stopAt]
  have g := equal q xs b h
  dsimp only at g
  have a := ForwardLoom.Balance.intervention ((station q xs).installed (entry q xs b))
    rfl (by rw [←Station.point,←start,g];omega) u
  rw [a,←Station.point,←start,g]
  cases b <;> simp

end Rule30.SparseTag.Lift
