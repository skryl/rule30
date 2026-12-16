import Rule30.MovingReelField

/-! For high input pairs the earlier result alternates forever.
Under the exact command protocol, two equal western halves cannot
use a variation of the current data to change either future pin. -/
namespace Rule30.MovingReel
open Routing.Op (LeftEq readied)

def repeatHigh : Pairs := fun _ => (true,true)

theorem repeatHigh.ones : Ones repeatHigh 0 := by intro i l;rfl

theorem high.flip (a b c : Bool) (k : Nat) :
    high repeatHigh a b c (k+2)=(!high repeatHigh a b c (k+1)) := by
  rw [high]
  exact (show ∀z,rule z true true=(!z) by decide) _

theorem high.twice (a b c : Bool) (k : Nat) :
    high repeatHigh a b c (k+3)=high repeatHigh a b c (k+1) := by
  rw [high.flip a b c (k+1),high.flip,Bool.not_not]

theorem high.parity (a b c : Bool) (k : Nat) :
    high repeatHigh a b c (k+1)=(rule a b c ^^ decide (k%2=1)) := by
  induction k with
  | zero => simp [high]
  | succ k ih =>
    rw [high.flip,ih]
    by_cases h : k%2=1
    · simp [h,show (k+1)%2=0 by omega]
    simp [h,show (k+1)%2=1 by omega]

theorem echo (a b c d e : Bool) (k : Nat) :
    run (path a b c d e repeatHigh) (103085+5*k) (-47572-3*↑k)=
      (rule (rule a b c) (rule b c d) (rule c d e) ^^ decide (k%2=1)) :=
  (levels a b c d e repeatHigh k).trans (high.parity _ _ _ k)

theorem changes {x : Row} {a b c : Bool} (h : Live x repeatHigh a b c)
    (u v w : Bool) (k : Nat) :
    run (assign x 0 u v w) (5*k+4) (-3*↑k)≠run x (5*k+4) (-3*↑k) ↔
      rule u v w≠rule a b c := by
  rw [(h.replaced u v w).read,h.read,high.parity,high.parity]
  exact (show ∀ i j e : Bool, (i ^^ e)≠(j ^^ e) ↔ i≠j by decide) _ _ _

theorem rawHolds (x : Row) : Holds x (!x 2) (!x 1) (x 0) := by
  intro i l
  have h : i=0 ∨ i=1 ∨ i=2 := by omega
  rcases h with h|h|h <;> subst i <;>
    simp [pins,digits,Nat.testBit] <;>
    cases x 0 <;> cases x 1 <;> cases x 2 <;> decide

theorem Holds.low {x : Row} {a b c : Bool} (h : Holds x a b c) :
    x 0=c ∧ x 1=(!b) := by
  cases a <;> cases b <;> cases c <;>
    exact ⟨(h 0 (by decide)).symm,(h 1 (by decide)).symm⟩

theorem independent {x y : Row} {a b c : Bool} {p : Pairs} (h : Live x p a b c)
    (l : LeftEq y x) (k : Nat) :
    let r := track y (k+1)
    LeftEq r (track x (k+1)) ∧ r 0=(p k).2 ∧ r 1=(!(p k).1) := by
  have g : Live y p (!y 2) (!y 1) (y 0) := ⟨l.trans h.1,rawHolds y⟩
  exact ⟨(g.west _).trans (h.west _).symm,(g.later k).2.low⟩

end Rule30.MovingReel
