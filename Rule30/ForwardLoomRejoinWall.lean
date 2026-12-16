import Rule30.ForwardLoomRejoinProgram

/-! The two 145-bit masks each occupy a finite part of the
western wall. Even when site 1 was high on an even tick, only
two sites of the following rail need to change in the proof. -/
namespace Rule30.ForwardLoom.Rejoin
open Seam Watched.Control

def patch (p : Rail) : Rail
  | 0 => !(p 0)
  | 1 => p 1 ^^ p 0
  | i+2 => p (i+2)

theorem near (p : Rail) (i : Nat) :
    shove (patch p) false (i+1)=shove p true (i+1) := by
  cases i with
  | zero => simp [shove,pairs,push,patch,localRule]
  | succ i =>
    have e : pairs (patch p) (false,false) (i+2)=pairs p (true,false) (i+2) := by
      induction i with
      | zero =>
        simp only [pairs,push,localRule,patch]
        cases p 0 <;> cases p 1 <;> rfl
      | succ i ih =>
        exact congrArg (push (p (i+2))) ih
    exact congrArg Prod.fst e

theorem both (p : Rail) : Probe.prepare (shove p true) false true=
    shove (shove (patch p) false) false := by
  funext i
  cases i with
  | zero => rfl
  | succ i =>
    have e : pairs (shove p true) (false,true) (i+1)=
        pairs (shove (patch p) false) (false,false) (i+1) := by
      induction i with
      | zero => rfl
      | succ i ih =>
        change push (shove p true (i+1)) (pairs (shove p true) (false,true) (i+1))=
          push (shove (patch p) false (i+1)) (pairs (shove (patch p) false) (false,false) (i+1))
        rw [near,ih]
    exact congrArg Prod.fst e

theorem same (p : Rail) (d : Bool) : Probe.prepare p true d=shove p true := by
  funext i
  cases i with
  | zero => rfl
  | succ i =>
    have e : pairs p (true,d) (i+1)=pairs p (true,false) (i+1) := by
      induction i with
      | zero => rfl
      | succ i ih => exact congrArg (push (p (i+1))) ih
    exact congrArg Prod.fst e

end Rule30.ForwardLoom.Rejoin
