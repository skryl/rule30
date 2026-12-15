import Rule30.DoubleTapeDispatch

/-! Synchronization under arbitrary higher input. At most 608
eight-tick steps suffice for the entire two-register packet. -/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape.Receiver.Wave.Dispatch
open Ruler
set_option Elab.async false

def edge (j : Int) (k : Nat) := j-16*k
def deck (x : Row) (j : Int) (k : Nat) (q p : Bool) :=
  Tail (frame x (8*k)) (edge j k) ∧ Fits (frame x (8*k)) (edge j k) 305 (packet q p)

def cycle (p : Bool) : Nat → Bool
  | 0 => p
  | n+1 => !(cycle p n)

variable {x : Row} {j : Int} {q p : Bool} {k n : Nat}

theorem fill (h : Tail x j) (n : Nat) (hi : n≤305) (k : Nat) (lo : 2*n≤k+2) :
    ∃ p, Fits (frame x (8*k)) (edge j k) n (packet (x j) p) := by
  induction n generalizing k with
  | zero => exact ⟨false,fun _ hi => False.elim (Nat.not_lt_zero _ hi)⟩
  | succ n ih =>
    by_cases start : n=0
    · subst n
      refine ⟨false,?_⟩
      intro i lt
      rw [show i=0 by omega,Int.natCast_zero,Int.add_zero,(pattern (x j) false).1]
      exact (h.shift k).2
    by_cases hit : n=pivot (x j)
    · obtain ⟨p,a⟩ := ih (by omega) k (by omega)
      rw [hit] at a ⊢
      exact choose a
    obtain ⟨p,a⟩ := ih (by omega) (k-2) (by omega)
    have f := extend (h.shift (k-2)).1 a start (by omega) hit
    rw [←Ruler.add,show 8*(k-2)+16=8*k by omega,
      show j-16*↑(k-2:Nat)-32=edge j k by unfold edge;omega] at f
    exact ⟨p,f⟩

theorem ready (h : Tail x j) (k : Nat) (lo : 608≤k) : ∃ p, deck x j k (x j) p := by
  obtain ⟨p,a⟩ := fill h 305 (by decide) k (by omega)
  exact ⟨p,(h.shift k).1,a⟩

theorem deck.next (h : deck x j k q p) : deck x j (k+1) q (!p) := by
  rw [deck,Nat.mul_succ,Ruler.add,show edge j (k+1)=edge j k-16 by unfold edge;omega]
  exact ⟨h.1.next,step h.1 (by decide) h.2⟩

theorem deck.always (h : deck x j k q p) (n : Nat) : deck x j (k+n) q (cycle p n) := by
  induction n with
  | zero => exact h
  | succ n ih => rw [cycle,←Nat.add_assoc];exact ih.next

theorem retain (h : Tail x j) (hi : n≤305) (f : Fits x j n (packet q p)) (t : Nat) :
    Fits (frame x (8*t)) (edge j t) n (packet q (cycle p t)) := by
  induction t with
  | zero => simpa only [Nat.mul_zero,Ruler.origin,edge,Int.natCast_zero,Int.mul_zero,
      Int.sub_zero,cycle] using f
  | succ t ih =>
    rw [Nat.mul_succ,Ruler.add,show edge j (t+1)=edge j t-16 by unfold edge;omega,cycle]
    exact step (h.shift t).1 hi ih

end Rule30.Rotor.Front.Pair.Compass.DoubleTape.Receiver.Wave.Dispatch
