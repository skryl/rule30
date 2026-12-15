import Rule30.ForwardLoomSelectGeometry

/-! Adjacent fields pass through two physical sites. A flip of either
one changes whether the alarm will ever occur. -/
namespace Rule30.SparseTag.Select
open ForwardLoom.Balance (Station exchange)
open ForwardLoom.Scale (detector)
open Rotor.Front.Pair.Compass.Bell.Aperture.Digits.Reflect (rank)

variable (q : Nat) (xs : Line) (b : Bool)

def Margin (a : Bool) :=
  ForwardLoom.Weave.score (station q xs).tape
    (run (start q xs b) (station q xs).ticks (station q xs).point)=
      (station q xs).threshold+4*a.toNat

theorem rising (n : Nat) : Margin q (field (n+1) n) b b := by
  have h := register q (field (n+1) n) b
  dsimp only at h
  rw [turned,exactField] at h
  unfold Margin
  cases b <;> simp [ForwardLoom.Balance.signed] at * <;> omega

theorem falling (n : Nat) : Margin q (field n (n+1)) b (!b) := by
  have h := register q (field n (n+1)) b
  dsimp only at h
  rw [turned,exactField] at h
  unfold Margin
  cases b <;> simp [ForwardLoom.Balance.signed] at * <;> omega

def second := (station q xs).ticks+stopAt q xs+612

theorem edge {a : Bool} (h : Margin q xs b a) :
    run (start q xs b) (second q xs) 612=a := by
  rw [second,Nat.add_assoc,run_add,start,stopAt]
  have fwd := ((station q xs).installed (entry q xs b)).edge rfl
  have g := h
  unfold Margin at g
  rw [Bool.eq_iff_iff,fwd (by rw [←Station.point,←start,g];omega),←Station.point,←start,g]
  cases a <;> simp

theorem returnTime {a : Bool} (h : Margin q xs b a) (u : Nat) :
    detector.fires (run (start q xs b) u) ↔ u=second q xs+612 ∧ a=true := by
  let t := (station q xs).ticks
  by_cases f : u≤t
  · have a : ¬ detector.fires (run (start q xs b) u) :=
      (station q xs).before ((station q xs).source (entry q xs b)) f
    have g : t≤second q xs := by unfold second t;omega
    simp [a,show u≠second q xs+612 by omega]
  have g := h
  unfold Margin at g
  have fwd := ((station q xs).installed (entry q xs b)).late rfl
    (by rw [←Station.point,←start,g];omega) (u-t)
  rw [←Station.point,←start,g,←run_add,
    show (station q xs).ticks+(u-t)=u from Nat.add_sub_of_le (by omega : t≤u)] at fwd
  rw [fwd,second,stopAt]
  unfold t at f
  cases a <;> simp <;> omega

theorem exchangeTime {a : Bool} (h : Margin q xs b a) (u : Nat) :
    detector.fires (run (exchange (run (start q xs b) (second q xs))) u) ↔
      u=612 ∧ a=false := by
  rw [second,Nat.add_assoc,run_add,start,stopAt]
  have g := h
  unfold Margin at g
  have fwd := ForwardLoom.Balance.intervention ((station q xs).installed (entry q xs b))
    rfl (by rw [←Station.point,←start,g];omega) u
  rw [fwd,←Station.point,←start,g]
  cases a <;> simp

end Rule30.SparseTag.Select
