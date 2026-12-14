import Rule30.QuickLibraryChainLocate

/-!
Observe the next level at the exact output of the preceding link.
Each of the two source values specifies one of two phase classes
on the slower clock. The class is computed from one raw source bit.
The clock describes the existing orbit and makes no changes to it.
-/
namespace Rule30.Quick.Seven.Library.Chain
open Braid

structure Stage where
  level : Nat
  base : Nat
  deriving DecidableEq, Repr

namespace Stage

def period (c : Stage) := span c.level

def input (c : Stage) (x : Row) := ray x c.level

def output (c : Stage) (x : Row) := ray x (c.level+1)

def rule (c : Stage) (x : Row) := plan x c.period (c.input x) (c.output x) c.base

def load (c : Stage) (m : Nat) := slot c.period c.base m

def fire (c : Stage) (x : Row) (m : Nat) := (c.rule x).fire c.period c.base m

def read (c : Stage) (x : Row) (m : Nat) := moving x (c.load m) (c.input x)

def datum (c : Stage) (x : Row) (m : Nat) := moving x (c.fire x m) (c.output x)

def phase (c : Stage) (x : Row) (v : Bool) := v ^^ c.read x 0

def child (c : Stage) (x : Row) (v : Bool) : Stage :=
  ⟨c.level+1,c.base+(c.rule x).delay+1+(c.phase x v).toNat*c.period⟩

variable {x : Row} (c : Stage) (h : Levels x)

theorem fires (m : Nat) : c.fire x m=c.load m+(c.rule x).delay :=
  slot_add _ _ _ _

theorem times (m : Nat) : c.load (m+1)=c.period+c.load m :=
  slot_succ _ _ _

theorem time_pair (m : Nat) : c.load (m+2)=2*c.period+c.load m :=
  slot_pair _ _ _

theorem entry (x : Row) (v : Bool) : (c.child x v).input x=c.output x := rfl

theorem pace (x : Row) (v : Bool) : (c.child x v).period=2*c.period := double _

theorem split (x : Row) (v : Bool) (m : Nat) :
    (c.child x v).load m=c.fire x (2*m+(c.phase x v).toNat)+1 := by
  rw [fires,load,pace,load,slot,slot,Nat.add_mul,←Nat.mul_assoc m,
    Nat.mul_comm m 2]
  dsimp only [child]
  omega

include h

theorem linked : Link x c.period (c.input x) (c.output x) c.base (c.rule x) :=
  calibrated (h c.level) (h.next _) _

theorem switches (m : Nat) : c.read x (m+1)=(!c.read x m) :=
  source (h c.level) _ _

theorem cycles (m : Nat) : c.read x (m+2)=c.read x m := by
  rw [c.switches h,c.switches h,Bool.not_not]

theorem pair (m : Nat) (v : Bool) :
    c.read x (2*m+(c.phase x v).toNat)=v := by
  induction m with
  | zero =>
    rw [Nat.mul_zero,Nat.zero_add,phase]
    cases e : c.read x 0 <;> cases v <;>
      first | exact e | exact (c.switches h 0).trans (by rw [e];rfl)
  | succ m ih =>
    rw [show 2*(m+1)+(c.phase x v).toNat=2*m+(c.phase x v).toNat+2 by omega,
      c.cycles h,ih]

theorem branch (m : Nat) :
    2*(m/2)+(c.phase x (c.read x m)).toNat=m := by
  have u := c.pair h (m/2) (c.read x m)
  by_cases e : m%2=0
  · cases w : c.phase x (c.read x m)
    · simp;omega
    rw [w,Bool.toNat_true,show 2*(m/2)=m by omega,c.switches h] at u
    cases v : c.read x m <;> simp [v] at u
  cases w : c.phase x (c.read x m)
  · rw [w,Bool.toNat_false,Nat.add_zero,show m=2*(m/2)+1 by omega] at u
    rw [show (2*(m/2)+1)/2=m/2 by omega,c.switches h] at u
    cases v : c.read x (2*(m/2)) <;> simp [v] at u
  simp
  omega

theorem handoff (m : Nat) :
    (c.child x (c.read x m)).load (m/2)=c.fire x m+1 := by
  rw [split,c.branch h]

theorem result (m : Nat) :
    (c.child x (c.read x m)).read x (m/2)=
      (c.datum x m ^^ (c.rule x).issue (c.read x m)) := by
  rw [read,c.handoff h,entry]
  exact ((c.linked h).writes m).1

theorem order (m : Nat) :
    c.load m≤c.fire x m ∧ c.fire x m<c.load (m+1) := by
  have u := (c.linked h).fast
  rw [fires,times]
  omega

end Stage

structure Visit where
  stage : Stage
  number : Nat
  deriving DecidableEq, Repr

namespace Visit

def launch (v : Visit) := v.stage.load v.number

def address (v : Visit) (x : Row) := v.stage.read x v.number

def advance (v : Visit) (x : Row) : Visit :=
  ⟨v.stage.child x (v.address x),v.number/2⟩

def path (v : Visit) (x : Row) : Nat → Visit
  | 0 => v
  | i+1 => (v.path x i).advance x

variable {x : Row} (v : Visit)

theorem level (x : Row) (i : Nat) : (v.path x i).stage.level=v.stage.level+i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [path,advance,Stage.child]
    exact congrArg Nat.succ ih

theorem unbounded (h : Levels x) (i : Nat) :
    (v.path x i).stage.input x≤v.stage.input x-↑i := by
  rw [Stage.input,level]
  exact h.depth _ _

theorem progression (h : Levels x) :
    (v.advance x).launch=v.stage.fire x v.number+1 ∧
      v.launch<(v.advance x).launch ∧
      (v.advance x).address x=
        (v.stage.datum x v.number ^^ (v.stage.rule x).issue (v.address x)) := by
  have e : (v.advance x).launch=v.stage.fire x v.number+1 := v.stage.handoff h v.number
  have g : v.launch≤v.stage.fire x v.number := (v.stage.order h v.number).1
  exact ⟨e,by omega,v.stage.result h v.number⟩

theorem later (h : Levels x) (i : Nat) :
    v.launch+i≤(v.path x i).launch := by
  induction i with
  | zero => exact Nat.le_refl _
  | succ i ih =>
    rw [path]
    have e := ((v.path x i).progression h).2.1
    omega

end Visit

end Rule30.Quick.Seven.Library.Chain
