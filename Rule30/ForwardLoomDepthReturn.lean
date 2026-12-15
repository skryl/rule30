import Rule30.ForwardLoomDepthGeometry

/-! Tie cases pass through two physical sites. A flip of either
one changes whether the alarm will ever occur. -/
namespace Rule30.SparseTag.Depth
open ForwardLoom.Balance (Station exchange)
open ForwardLoom.Scale (detector)
open Rotor.Front.Pair.Compass.Bell.Aperture.Digits.Reflect (rank)

variable (m : Nat) (b : Bool)

theorem setup : decision (size m m)=(station m m).ticks+
    ForwardLoom.Scale.stop (station m m).tape (station m m).threshold+612 := by
  rw [decision,(geometry m m).1,(geometry m m).2.2]

theorem edge :
    run (start m m b) (decision (size m m)) 612=b := by
  rw [setup,Nat.add_assoc,run_add,start]
  have a := ((station m m).installed (entry m m b)).edge rfl
  have g := measured m b
  dsimp only at g
  rw [Bool.eq_iff_iff,a (by rw [←Station.point,←start,g];omega),←Station.point,←start,g]
  cases b <;> simp

theorem returnTime (u : Nat) :
    detector.fires (run (start m m b) u) ↔ u=decision (size m m)+612 ∧ b=true := by
  let t := (station m m).ticks
  by_cases f : u≤t
  · have a : ¬ detector.fires (run (start m m b) u) :=
      (station m m).before ((station m m).source (entry m m b)) f
    have g : t≤decision (size m m) := by rw [setup];unfold t;omega
    simp [a,show u≠decision (size m m)+612 by omega]
  have g := measured m b
  dsimp only at g
  have a := ((station m m).installed (entry m m b)).late rfl
    (by rw [←Station.point,←start,g];omega) (u-t)
  rw [←Station.point,←start,g,←run_add,
    show (station m m).ticks+(u-t)=u from Nat.add_sub_of_le (by omega : t≤u)] at a
  rw [a,setup]
  unfold t at f
  cases b <;> simp <;> omega

theorem exchangeTime (u : Nat) :
    detector.fires (run (exchange (run (start m m b) (decision (size m m)))) u) ↔
      u=612 ∧ b=false := by
  rw [setup,Nat.add_assoc,run_add,start]
  have g := measured m b
  dsimp only at g
  have a := ForwardLoom.Balance.intervention ((station m m).installed (entry m m b))
    rfl (by rw [←Station.point,←start,g];omega) u
  rw [a,←Station.point,←start,g]
  cases b <;> simp

end Rule30.SparseTag.Depth
