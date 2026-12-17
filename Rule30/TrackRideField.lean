import Rule30.TrackGraftFinal

/-! A certificate for a finite interval during a raw Rule 30 run.
The western edge of the coordinates moves left one site per tick.
We retain exactly the bits whose backward cones fit the interval. -/
namespace Rule30.TrackRide
open TrackBrake (iterate word)
open TrackGraft (flip)
set_option Elab.async false

def Field (x : Row) (a : Int) (s n u : Nat) :=
  ∀i : Nat,2*s≤i → i<n → x (a+↑i-↑s)=u.testBit i

variable {x : Row} {a : Int} {s n u : Nat}

theorem Field.next (h : Field x a s n u) : Field (step x) a (s+1) n (word u) := by
  intro i l r
  rw [step,show a+↑i-↑(s+1:Nat)-1=a+↑(i-2:Nat)-↑s by omega,
    show a+↑i-↑(s+1:Nat)+1=a+↑i-↑s by omega,
    show a+↑i-↑(s+1:Nat)=a+↑(i-1:Nat)-↑s by omega,
    h _ (by omega) (by omega),h _ (by omega) (by omega),h _ (by omega) r]
  rw [localRule,word,Nat.testBit_xor,Nat.testBit_or,Nat.testBit_shiftLeft,
    Nat.testBit_shiftLeft,decide_eq_true (by omega),decide_eq_true (by omega),
    Bool.true_and,Bool.true_and]

theorem Field.advance (h : Field x a s n u) (t : Nat) :
    Field (run x t) a (s+t) n (iterate u t) := by
  induction t generalizing x s u with
  | zero => exact h
  | succ t ih =>
    rw [iterate,Nat.add_comm t 1,run_add,←Nat.add_assoc]
    exact ih h.next

theorem Field.edit (h : Field x a s n u) (p : Nat) (z : Int) (e : z=a+↑p-↑s) :
    Field (flip x z) a s n (u ^^^ (1 <<< p)) := by
  intro i l r
  rw [TrackGraft.flip,h i l r,Nat.testBit_xor,Nat.one_shiftLeft,Nat.testBit_two_pow]
  by_cases q : p=i
  · rw [if_pos (by omega),decide_eq_true q,Bool.xor_true]
  rw [if_neg (by omega),decide_eq_false q,Bool.xor_false]

theorem Field.at_site (h : Field x a s n u) (i : Nat) (z : Int)
    (e : z=a+↑i-↑s) (l : 2*s≤i) (r : i<n) : x z=u.testBit i := by rw [e,h i l r]

end Rule30.TrackRide
