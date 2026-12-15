import Rule30.CompassPerchEdge

/-!
A raw positive alarm for a head one on an arbitrary cyclic table.
The one and zero branches use the same gap, namely the zero-pop
duration. The test is sought only in a bounded window at the
computed tap. The visit and tap still have to be qualified.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Perch

open Pulse (Word)
open Queue (launch body Splice skip)
open Queue.Tower (Tail)

def lit (w : Word) := w.head?.getD false
def age (j : Nat) (w : Word) := launch j w+skip j false
def beam (s : Splice) (j : Nat) := s.tap (j+1)

theorem factor (j : Nat) (w : Word) :
    age j w=2^(j+1)*(body w/2+2) := by
  have a : body w/2*2=body w := by have := Queue.twice w;omega
  rw [age,Queue.formula,skip,if_neg (by decide : ¬false=true),Nat.pow_succ,
    Nat.mul_assoc,Nat.mul_add 2, Nat.mul_comm 2 (body w/2),a]
  simp only [Nat.mul_add,Nat.mul_one]
  omega

theorem parity (w : Word) : decide ((body w/2+2)%2=1)=lit w := by
  cases w with
  | nil => rfl
  | cons b w =>
    cases b <;> simp [body,lit,Bool.toNat] <;> omega

variable (s : Splice) {d : Int}

theorem sample (j : Nat) (w : Word) :
    s.row (age j w) (beam s j)=(s.u (beam s j) ^^ lit w) := by
  rw [beam,factor,←Nat.zero_add (2^(j+1)*_),s.stride,s.zero,parity]

theorem clear (j : Nat) (w : Word) (i : Int) (h : beam s j<i) :
    s.row (age j w) i=s.u i := by
  rw [factor,←Nat.zero_add (2^(j+1)*_),s.periodic _ _ _ _ h,s.zero]

theorem edge (a : Tail s.u d) (j : Nat) (w : Word) (h : beam s j+631≤d) :
    Edge (s.row (age j w)) d (beam s j) (lit w) := by
  intro i lo hi
  rw [←agrees a _ (by omega)]
  rcases show beam s j=i ∨ beam s j<i by omega with rfl|l
  · rw [sample,decide_eq_true rfl,Bool.and_true]
  rw [clear s _ _ _ l,decide_eq_false (by omega),Bool.and_false,Bool.xor_false]

theorem observe (a : Tail s.u d) (j : Nat) (w : Word) (h : beam s j+631≤d) :
    let x := s.q.after (s.deck j w) (skip j false)
    (Joint x (beam s j) ↔ lit w=true) ∧
    (Spatial x (beam s j) ↔ lit w=true) ∧
    (Temporal x (beam s j) ↔ lit w=true) := by
  have g := (edge s a j w h).exact
  rw [age,s.add] at g
  exact g

end Rule30.Rotor.Front.Pair.Compass.Perch
