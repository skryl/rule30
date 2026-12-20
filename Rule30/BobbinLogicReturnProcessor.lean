import Rule30.BobbinLogicReturnComplexityBinary

/-! Phase packets for an explicit circuit program on five-rule Bobbin.
Each ten-sweep certificate checks that the high population does not
increase between packet boundaries. Packet labels describe only the
proof. The run receives no commands other than its five fixed rules. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls.Query.Processor
open Action (act below rep)
open Drift (Sends)
set_option Elab.async false

inductive Frame where
  | wait : Bool → Frame
  | fire : Bool → Frame
  | done
open Frame

def phases : Frame → Tape
  | .wait false => [1,0,4,0,0,0,1,0,4,0]
  | .wait true  => [1,4,0,1,4,0,1,0,4,0]
  | .fire false => [1,0,4,0,0,0,1,1,4,0]
  | .fire true  => [1,4,0,1,4,0,1,1,4,0]
  | .done       => [0,4,0,0,0,1,0,4,0,1]

def marks (xs : List Frame) := xs.flatMap phases
def request (xs : List Bool) := xs.map wait
def blank (n : Nat) := List.replicate n (wait false)
def spent (n : Nat) := List.replicate n done

theorem phases_length (p : Frame) : (phases p).length=10 := by
  cases p with
  | wait b | fire b => cases b <;> rfl
  | done => rfl

theorem marks_length (xs : List Frame) : (marks xs).length=10*xs.length := by
  induction xs with
  | nil => rfl
  | cons p xs ih =>
    rw [marks,List.flatMap_cons,List.length_append,←marks,phases_length,ih,List.length_cons]
    omega

inductive Emits : List Frame → Tape → List Frame → Tape → Prop where
  | nil (u) : Emits [] u [] u
  | cons {x y xs ys u v w} :
      Sends (phases x) u (phases y) v → v.length≤u.length →
      Emits xs v ys w → Emits (x::xs) u (y::ys) w

variable {x y : Frame} {xs ys zs as bs : List Frame} {u v w p q : Tape}

theorem once (a : Sends (phases x) u (phases y) v) (b : v.length≤u.length) :
    Emits [x] u [y] v := .cons a b (.nil _)

theorem Emits.route (a : Emits xs u ys v) : Sends (marks xs) u (marks ys) v := by
  induction a with
  | nil => exact ⟨rfl,rfl⟩
  | cons g _ _ ih =>
    rw [marks,marks,List.flatMap_cons,List.flatMap_cons]
    exact g.thenRun ih

theorem Emits.length (a : Emits xs u ys v) : v.length≤u.length := by
  induction a with
  | nil => exact Nat.le_refl _
  | cons _ f _ ih => exact Nat.le_trans ih f

theorem Emits.serial (a : Emits xs u ys v) (b : Emits as v bs w) :
    Emits (xs++as) u (ys++bs) w := by
  induction a with
  | nil => exact b
  | cons g l _ ih => exact .cons g l (ih b)

theorem Emits.join (a : Emits xs u ys v) (b : Emits ys p zs q) :
    Emits xs (u++p) zs (v++q) := by
  induction a generalizing p q zs with
  | nil =>
    cases b
    exact .nil _
  | cons g l _ ih =>
    cases b with
    | cons h k r =>
      exact .cons (g.join h) (by rw [List.length_append,List.length_append];omega) (ih r)

theorem idle (xs : List Frame) : Emits xs [] xs [] := by
  induction xs with
  | nil => exact .nil _
  | cons _ _ ih => exact .cons (Sends.empty _) (Nat.le_refl _) ih

theorem Emits.bound (a : Emits xs u ys v) (k : Nat) :
    (Action.below u (marks (xs.take k))).length≤u.length := by
  induction a generalizing k with
  | nil => rw [List.take_nil]; exact Nat.le_refl _
  | @cons x y xs ys u v w g l _ ih =>
    cases k with
    | zero => exact Nat.le_refl _
    | succ k =>
      rw [List.take_succ_cons,marks,List.flatMap_cons,Action.below.append,g.2]
      exact Nat.le_trans (ih k) l

theorem request_add (xs ys : List Bool) :
    request (xs++ys)=request xs++request ys := List.map_append

theorem blank_one (n : Nat) : blank (n+1)=wait false::blank n := List.replicate_succ
theorem spent_one (n : Nat) : spent (n+1)=done::spent n := List.replicate_succ

end Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls.Query.Processor
