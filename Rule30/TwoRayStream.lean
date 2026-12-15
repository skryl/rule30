import Rule30.TwoRayWalk

/-!
Recover the requested word in chronological order. Only a fixed
header is read on the original row. For each subsequent data bit,
wait for a recurrence, read one current site and AND with the last
bit of the same lane. There is no need for a second snapshot or a
record of the earlier data. The addresses and delays still grow.
-/
namespace Rule30.Two.Ray.Stream
open Arithmetic
open Transit.Post (marker ray rays)
variable {m : Nat}

def ref (t i : Nat) := t+16*2^i

theorem echo (t i j : Nat) (h : j≤i+2) :
    raw (bank (ref t i)) j=raw (bank t) j := by
  have g := rays.right (i+4) t 1 (rays.earlier (show j<i+4 by omega))
  rw [Nat.one_mul,Nat.mul_one,Nat.pow_add,Nat.mul_comm] at g
  exact g

/-- For output position i+1, where to read on the source lane. -/
def fromSlot (op : Instr (Label m)) (x : Bool) (i : Nat) :=
  match op, x with
  | .incX _, true | .incY _, false => i
  | .decX _ _, true | .decY _ _, false => i+2
  | _, _ => i+1

theorem nearby (op : Instr (Label m)) (x : Bool) (i : Nat) :
    index m x (fromSlot op x i)≤index m x (i+1)+2 := by
  cases op <;> cases x <;> cases i <;> simp [fromSlot,index] <;> omega

/-- The finite state at the end of the physical decision. -/
structure Control (m : Nat) where
  op : Instr (Label m)
  following : Label m
  front : Bool → Bool

def start (p : Table m) (z : Row) : Control m :=
  ⟨p (label m z),next p z,fun x => send p z x 0⟩

/-- Each recursive call is just the previous bit, retained for one pair. -/
def emit (u : Control m) (t : Nat) (x : Bool) : Tape
  | 0 => u.front x
  | i+1 =>
    let atTime := ref t (index m x (i+1))
    emit u t x i && raw (bank atTime) (index m x (fromSlot u.op x i))

def wire (p : Table m) (t : Nat) :=
  let u := start p (bank t)
  pack p u.following (emit u t true) (emit u t false)

variable {p : Table m} {t : Nat} {c : State m}

private theorem source (p : Table m) (c : State m) (x : Bool) (i : Nat)
    (l : i<count (step p c) x) :
    fromSlot (p c.pc) x i≤count c x ∧
    (fromSlot (p c.pc) x i<count c x ↔ i+1<count (step p c) x) := by
  rw [step] at *
  cases e : p c.pc <;> cases x <;>
    simp only [e,fromSlot,count,Bool.false_eq_true,if_true,if_false] at *
  all_goals first | (simp_all <;> omega) | (split at l <;> simp_all <;> omega)

theorem emitted (h : Holds p c t) (x : Bool) :
    emit (start p (bank t)) t x=unary (count (step p c) x) := by
  funext i
  induction i with
  | zero => exact congrFun (h.send x) 0
  | succ i ih =>
    rw [emit,ih]
    by_cases l : i<count (step p c) x
    · obtain ⟨a,b⟩ := source p c x i l
      simp only [start,h.label,echo _ _ _ (nearby _ _ _),h.bit x a,
        unary,decide_eq_true l,Bool.true_and,decide_eq_decide]
      exact b
    simp only [unary,decide_eq_false l,decide_eq_false
      (show ¬i+1<count (step p c) x by omega),Bool.false_and]

theorem wired (h : Holds p c t) : wire p t=code p (step p c) := by
  rw [wire]
  simp only [emitted h]
  change pack p (next p (bank t)) _ _=_
  rw [h.next]
  rfl

def complete (u : Control m) (t i : Nat) :=
  !(emit u t true i || emit u t false i)

/-- Scan through the header and through the first jointly absent pair. -/
def length (p : Table m) (t : Nat) :=
  8+m+2*Odometer.first (complete (start p (bank t)) t) (t+2)

theorem length_eq (h : Holds p c t) : length p t=size (step p c) := by
  have e : complete (start p (bank t)) t=
      fun i => !(send p (bank t) true i || send p (bank t) false i) := by
    funext i
    simp only [complete,emitted h,h.send]
  rw [length,e]
  exact h.span

theorem stop_at (h : Holds p c t) (i : Nat) :
    complete (start p (bank t)) t i=true ↔ max (step p c).x (step p c).y≤i := by
  simp [complete,emitted h,count,unary]
  omega

end Rule30.Two.Ray.Stream
