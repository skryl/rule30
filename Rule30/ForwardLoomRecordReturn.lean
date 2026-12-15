import Rule30.ForwardLoomRecordGeometry

/-! Tie cases pass through two physical sites. A flip of either
one changes whether the alarm will ever occur. -/
namespace Rule30.SparseTag.Record
open ForwardLoom.Balance (Station exchange)
open ForwardLoom.Scale (detector)
open Rotor.Front.Pair.Compass.Bell.Aperture.Digits.Reflect (rank)

variable (xs : Bits) (b : Bool)

def second := (station xs (age xs)).ticks+stopAt xs (age xs)+612

theorem edge (h : rank (false::xs)=0) :
    run (start xs (age xs) b) (second xs) 612=b := by
  rw [second,Nat.add_assoc,run_add,start,stopAt]
  have a := ((station xs (age xs)).installed (entry xs b)).edge rfl
  have g := equal xs b h
  dsimp only at g
  rw [Bool.eq_iff_iff,a (by rw [←Station.point,←start,g];omega),←Station.point,←start,g]
  cases b <;> simp

theorem returnTime (h : rank (false::xs)=0) (u : Nat) :
    detector.fires (run (start xs (age xs) b) u) ↔ u=second xs+612 ∧ b=true := by
  let t := (station xs (age xs)).ticks
  by_cases f : u≤t
  · have a : ¬ detector.fires (run (start xs (age xs) b) u) :=
      (station xs (age xs)).before ((station xs (age xs)).source (entry xs b)) f
    have g : t≤second xs := by unfold second t;omega
    simp [a,show u≠second xs+612 by omega]
  have g := equal xs b h
  dsimp only at g
  have a := ((station xs (age xs)).installed (entry xs b)).late rfl
    (by rw [←Station.point,←start,g];omega) (u-t)
  rw [←Station.point,←start,g,←run_add,
    show (station xs (age xs)).ticks+(u-t)=u from Nat.add_sub_of_le (by omega : t≤u)] at a
  rw [a,second,stopAt]
  unfold t at f
  cases b <;> simp <;> omega

theorem exchangeTime (h : rank (false::xs)=0) (u : Nat) :
    detector.fires (run (exchange (run (start xs (age xs) b) (second xs))) u) ↔
      u=612 ∧ b=false := by
  rw [second,Nat.add_assoc,run_add,start,stopAt]
  have g := equal xs b h
  dsimp only at g
  have a := ForwardLoom.Balance.intervention ((station xs (age xs)).installed (entry xs b))
    rfl (by rw [←Station.point,←start,g];omega) u
  rw [a,←Station.point,←start,g]
  cases b <;> simp

end Rule30.SparseTag.Record
