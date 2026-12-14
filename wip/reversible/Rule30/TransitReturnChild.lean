import Rule30.TransitFactorCodes

/-!
When the first bit is adjoined to the exterior, the new return
map is one of the two factors. Which one depends on whether
the old map switches the first bit. The other factor does not
affect the entire remaining sequence of doubling decisions.
-/
namespace Rule30.Controlled.Exact.Lift
open Arithmetic

def child (b : Bool) (f : Transform) := factors b f (chi f 0)
def passes (f : Transform) := if chi f 0 then 2 else 1

variable {n : Nat} {s : Phase} {f : Transform}

theorem child_tri (t : Unitriangular f) (b : Bool) : Unitriangular (child b f) := by
  unfold child
  cases chi f 0
  · exact branch_tri t _
  exact (branch_tri t _).comp (branch_tri t _)

theorem Profile.child (h : Profile s (n+1) f) (b : Bool) :
    Profile (s.advance (chi f 0)) n (Lift.child b f) := by
  unfold Lift.child
  cases chi f 0
  · exact h.first b
  exact h.both b

theorem at_root (a : Unitriangular f) (x : Tape) : tap f x 0 = chi f 0 := by
  rw [← push_rest x]
  change (f (push (x 0) (rest x)) 0 ^^ x 0) = chi f 0
  rw [root_move a,push]
  simp [Bool.xor_assoc]

theorem one_pass (t : Unitriangular f) (b : Bool) (x : Tape) :
    iterate f (passes f) (push b x) = push b (child b f x) := by
  unfold child passes
  cases e : chi f 0
  · change f (push b x) = _
    rw [root_move t,e,Bool.false_xor]
    rfl
  change f (f (push b x)) = _
  rw [root_move t,e,root_move t,e]
  simp [Bool.xor_assoc]
  rfl

theorem child_iteration (t : Unitriangular f) (b : Bool) (x : Tape) (k : Nat) :
    iterate f (passes f*k) (push b x) = push b (iterate (child b f) k x) := by
  induction k with
  | zero => simp [iterate]
  | succ k ih =>
    rw [Nat.mul_succ,iterate_add,ih,one_pass t];rfl

theorem child_period (t : Unitriangular f) (b : Bool) (x : Tape) (n : Nat) :
    period f (push b x) (n+1) = passes f * period (child b f) x n := by
  induction n with
  | zero =>
    unfold passes
    rw [period (child b f) x 0,Nat.mul_one,← at_root t (push b x)]
    cases p : tap f (push b x) 0
    · rw [stay p];rfl
    rw [twice p];rfl
  | succ n ih =>
    rw [period,ih,child_iteration t,push,push,period (child b f) x (n+1)]
    split <;> simp only [Nat.mul_add]

theorem child_tap (t : Unitriangular f) (b : Bool) (x : Tape) (n : Nat) :
    tap f (push b x) (n+1) = tap (child b f) x n := by
  rw [tap,child_period t,child_iteration t];rfl

def descend (f : Transform) (x : Tape) : Nat → Transform
  | 0 => f
  | n+1 => child (x n) (descend f x n)

theorem descend_succ (f : Transform) (b : Bool) (x : Tape) (n : Nat) :
    descend f (push b x) (n+1) = descend (child b f) x n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [descend,push,ih];rfl

theorem read_child (t : Unitriangular f) (x : Tape) (n : Nat) :
    tap f x n = chi (descend f x n) 0 := by
  induction n generalizing x f with
  | zero => exact at_root t _
  | succ n ih =>
    rw [← push_rest x,child_tap t,descend_succ,ih (child_tri t _)]

theorem descent (t : Unitriangular f) (x : Tape) {m : Nat} (h : Flat m f) (l : n≤m) :
    Profile (report (tap f x) n).phase (m-n) (descend f x n) := by
  induction n with
  | zero => exact ⟨t,h,fun _ _ e => False.elim e⟩
  | succ n ih =>
    have p := ih (by omega)
    rw [show m-n=m-(n+1)+1 by omega] at p
    rw [report,Log.write,read_child t,descend]
    exact p.child _

end Rule30.Controlled.Exact.Lift
