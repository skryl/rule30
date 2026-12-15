import Rule30.ForwardLoomProbeSignal

/-! For every depth and comparison the west background is the
same alternating row. Four cells per tick suffice. -/
namespace Rule30.ForwardLoom.Probe
open Watched.Control

def Fixed (p : Rail) (n : Nat) := ∀i≥n,p i=endClock i

theorem settles (a : Pair) (i : Nat) :
    (push (endClock (i+3)) (push (endClock (i+2)) (push (endClock (i+1))
      (push (endClock i) a)))).1=endClock (i+4) := by
  have z : ∀a : Pair,∀b : Bool,
      (push (!b) (push b (push (!b) (push b a)))).1=b := by
    rintro ⟨f,g⟩ b;cases f <;> cases g <;> cases b <;> rfl
  have e : endClock (i+2)=endClock i := by
    unfold endClock;simp only [decide_eq_decide];omega
  have f : endClock (i+4)=endClock i := by
    unfold endClock;simp only [decide_eq_decide];omega
  have g : endClock (i+1)=(!endClock i) := by
    unfold endClock
    rcases show i%2=0 ∨ i%2=1 by omega with h|h
    · rw [h,show (i+1)%2=1 by omega];rfl
    rw [h,show (i+1)%2=0 by omega];rfl
  have h : endClock (i+3)=(!endClock i) := by
    unfold endClock
    rcases show i%2=0 ∨ i%2=1 by omega with h|h
    · rw [h,show (i+3)%2=1 by omega];rfl
    rw [h,show (i+3)%2=0 by omega];rfl
  rw [e,f,g,h,z]

theorem Fixed.more {p : Rail} {n : Nat} (h : Fixed p n) (c d : Bool) :
    Fixed (prepare p c d) (n+4) := by
  intro i l
  obtain ⟨j,e,rfl⟩ : ∃j,n≤j ∧ i=j+4 := ⟨i-4,by omega,by omega⟩
  rw [prepare,pairs,pairs,pairs,pairs,h _ (by omega),h _ (by omega),h _ (by omega),h _ e,
    settles]

theorem Fixed.prepend {p : Rail} {n : Nat} (h : Fixed p n) (w : Bits) (x : Nat) :
    Fixed (arm w x p) (n+4*w.length) := by
  induction w generalizing x with
  | nil => exact h
  | cons c w ih =>
    rw [List.length_cons,Nat.mul_succ,←Nat.add_assoc,arm]
    exact (ih _).more _ _

theorem fixed (x y r : Nat) :
    Fixed (west x y r) (4*(stop r (extra x y r)+1)) := by
  have h : Fixed settle 0 := fun _ _ => rfl
  have a := h.prepend (route r (extra x y r) x) x
  rw [Nat.zero_add,route_length] at a
  exact a

end Rule30.ForwardLoom.Probe
