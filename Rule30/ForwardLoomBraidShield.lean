import Rule30.ForwardLoomBraidWriter

/-! A finite prefix can survive more ticks than its width. When the
rightmost known cell is high, its next update ignores the unknown
neighbor. The bound works for every infinite eastern continuation. -/
namespace Rule30.ForwardLoom.Braid.Intake
open Seam Rejoin
open Watched (tick)
open Watched.Control (Rail shove)

def width (x n : Nat) := if x.testBit (n-1) then n else n-1
def reach : Plan → Nat → Nat → Nat
  | [],_,n => n
  | (c,_)::w,x,n => reach w (tick true (tick c x)) (width (tick c x) (width x n))

variable {X Y : Row} {p : Rail} {x n : Nat} {w : Plan}

theorem narrows (x n : Nat) : width x n≤n := by
  unfold width
  split <;> omega

theorem le (w : Plan) (x n : Nat) : reach w x n≤n := by
  induction w generalizing x n with
  | nil => exact Nat.le_refl n
  | cons a w ih =>
    obtain ⟨c,d⟩ := a
    exact Nat.le_trans (ih _ _) (Nat.le_trans (narrows _ _) (narrows _ _))

theorem one (h : LeftOf X (Watched.Control.build p x) n) (l : 0<n) :
    LeftOf (run X 1) (run (Watched.Control.build p x) 1) (width x n) := by
  intro i u
  rw [run,run,run,run,Rule30.step,Rule30.step]
  have v := narrows x n
  rw [h _ (by omega),h _ (by omega)]
  by_cases e : i+1≤↑n
  · rw [h _ e]
  have z : i=1+↑(n-1:Nat) := by omega
  have t : x.testBit (n-1)=true := by
    unfold width at u
    split at u <;> first | assumption | omega
  rw [z,Watched.Control.right,t,localRule,localRule]
  simp

theorem watch (h : LeftOf X (visit w p x) n) (a : Rejoin.fits w x=true)
    (u : 2≤reach w x n) :
    LeftOf (run X (2*w.length)) (Watched.Control.build p (sweep w x)) (reach w x n) ∧
      ∀j,j<w.length → beat X j=true := by
  induction w generalizing X x n with
  | nil => exact ⟨h,fun _ l => by simp at l⟩
  | cons b w ih =>
    obtain ⟨c,d⟩ := b
    have q := le w (tick true (tick c x)) (width (tick c x) (width x n))
    rw [reach] at u
    have t := narrows (tick c x) (width x n)
    have r := narrows x n
    have e : LeftOf (run X 1) (run (visit ((c,d)::w) p x) 1) (width x n) := one h (by omega)
    rw [Rejoin.advance _ _ _ _ _ a] at e
    have g := one e (by omega)
    have j := Rejoin.pair c d w p x a
    rw [show (2:Nat)=1+1 by rfl,run_add,Rejoin.advance _ _ _ _ _ a] at j
    rw [j,←run_add] at g
    rw [Rejoin.fits,Bool.and_eq_true] at a
    obtain ⟨v,y⟩ := ih g a.2 u
    rw [List.length_cons,Nat.mul_succ,Nat.add_comm,run_add]
    refine ⟨v,?_⟩
    intro k z
    cases k with
    | zero =>
      change run X 1 0=true
      rw [e _ (by omega)]
      rfl
    | succ k =>
      rw [beat,show 2*(k+1)+1=2+(2*k+1) by omega,run_add]
      exact y k (by omega)

end Rule30.ForwardLoom.Braid.Intake
