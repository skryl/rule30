import Rule30.TwoColumnHeightFour

/-!
A sufficient condition for pruning a prefix in the executable sieve.
If both displacements over a loop are nonnegative and no increasing
axis took a zero exit on it, the loop can repeat forever.
-/
namespace Rule30.Two.Column.Path.Height
open Reach
open Ray (Table State)
open Paths (chosen)
variable {m : Nat} {p : Table m} {s : State m} {h n dx dy : Nat}

def lift (s : State m) (dx dy : Nat) : State m := ⟨s.pc,s.x+dx,s.y+dy⟩

def openLoop (p : Table m) (s : State m) (n dx dy : Nat) :=
  ∀ k, k<n → let d := (chosen p (stateAt p s k)).1
    (d=.zeroX → dx=0) ∧ (d=.zeroY → dy=0)

private theorem lifts (v : State m)
    (a : (chosen p v).1=.zeroX → dx=0) (b : (chosen p v).1=.zeroY → dy=0) :
    step p (lift v dx dy)=lift (step p v) dx dy := by
  cases g : p v.pc with
  | decX i j =>
    by_cases e : v.x=0
    · have := a (by simp [chosen,g,e])
      simp [step,lift,this,e,g]
    have l : v.x+dx≠0 := by omega
    simp [step,lift,e,l,g]
    omega
  | decY i j =>
    by_cases e : v.y=0
    · have := b (by simp [chosen,g,e])
      simp [step,lift,this,e,g]
    have l : v.y+dy≠0 := by omega
    simp [step,lift,e,l,g]
    omega
  | _ => simp [step,lift,g,Nat.add_right_comm]

theorem repeated (v : openLoop p s n dx dy) (r : Nat) :
    stateAt p (lift s (dx*r) (dy*r)) n=lift (stateAt p s n) (dx*r) (dy*r) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [last,last p s,ih (fun k e => v k (by omega))]
    apply lifts
    · intro e;rw [(v n (by omega)).1 e,Nat.zero_mul]
    intro e;rw [(v n (by omega)).2 e,Nat.zero_mul]

theorem skip (a : First.atStep p s h) (e : 0<n) (d : n≤h)
    (f : stateAt p s n=lift s dx dy) (v : openLoop p s n dx dy) : False := by
  have power (r : Nat) : stateAt p s (n*r)=lift s (dx*r) (dy*r) := by
    induction r with
    | zero => simp [stateAt,iterateSource,lift]
    | succ k ih =>
      rw [Nat.mul_succ,add,ih,repeated v,f]
      simp [lift,Nat.mul_succ,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]
  have r := Nat.mod_lt h e
  have t : stopped p (stateAt p s h) := a.1
  have l : openLoop p s (h%n) dx dy := fun k b => v k (by omega)
  rw [← Nat.div_add_mod h n,add,power,repeated l] at t
  exact a.2 (h%n) (by omega) t

end Rule30.Two.Column.Path.Height
