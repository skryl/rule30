import Rule30.ForwardLoomStrikeGeometry

/-! The two diagonals pass through two physical sites. A flip of either
one changes whether the alarm will ever occur. -/
namespace Rule30.SparseTag.Strike
open Offset (width pair fields raw length central representative chosen center source)
open ForwardLoom.Balance (Station exchange)
open ForwardLoom.Scale (detector)

variable (d m n : Nat) (b : Bool)

def Margin (a : Bool) :=
  ForwardLoom.Weave.score (station d m n).tape
    (run (start d m n b) (station d m n).ticks (station d m n).point)=
      (station d m n).threshold+4*a.toNat

theorem rising : Margin d (n+1) n b b := by
  have h := register d (n+1) n b
  dsimp only at h
  rw [receives d (n+1) n b (.inr rfl)] at h
  unfold Margin
  cases b <;> simp [ForwardLoom.Balance.signed] at * <;> omega

theorem falling : Margin d n n b (!b) := by
  have h := register d n n b
  dsimp only at h
  rw [receives d n n b (.inl rfl)] at h
  unfold Margin
  cases b <;> simp [ForwardLoom.Balance.signed] at * <;> omega

def checkpoint := (station d m n).ticks+stopAt d m n+612

theorem edge {a : Bool} (h : Margin d m n b a) :
    run (start d m n b) (checkpoint d m n) 612=a := by
  rw [checkpoint,Nat.add_assoc,run_add,start,stopAt]
  have fwd := ((station d m n).installed (entry d m n b)).edge rfl
  have g := h
  unfold Margin at g
  rw [Bool.eq_iff_iff,fwd (by rw [←Station.point,←start,g];omega),←Station.point,←start,g]
  cases a <;> simp

theorem returnTime {a : Bool} (h : Margin d m n b a) (u : Nat) :
    detector.fires (run (start d m n b) u) ↔ u=checkpoint d m n+612 ∧ a=true := by
  let t := (station d m n).ticks
  by_cases f : u≤t
  · have a : ¬ detector.fires (run (start d m n b) u) :=
      (station d m n).before ((station d m n).source (entry d m n b)) f
    have g : t≤checkpoint d m n := by unfold checkpoint t;omega
    simp [a,show u≠checkpoint d m n+612 by omega]
  have g := h
  unfold Margin at g
  have fwd := ((station d m n).installed (entry d m n b)).late rfl
    (by rw [←Station.point,←start,g];omega) (u-t)
  rw [←Station.point,←start,g,←run_add,
    show (station d m n).ticks+(u-t)=u from Nat.add_sub_of_le (by omega : t≤u)] at fwd
  rw [fwd,checkpoint,stopAt]
  unfold t at f
  cases a <;> simp <;> omega

theorem exchangeTime {a : Bool} (h : Margin d m n b a) (u : Nat) :
    detector.fires (run (exchange (run (start d m n b) (checkpoint d m n))) u) ↔
      u=612 ∧ a=false := by
  rw [checkpoint,Nat.add_assoc,run_add,start,stopAt]
  have g := h
  unfold Margin at g
  have fwd := ForwardLoom.Balance.intervention ((station d m n).installed (entry d m n b))
    rfl (by rw [←Station.point,←start,g];omega) u
  rw [fwd,←Station.point,←start,g]
  cases a <;> simp

end Rule30.SparseTag.Strike
