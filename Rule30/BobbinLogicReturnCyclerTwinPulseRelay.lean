import Rule30.BobbinLogicReturnCyclerTwinPulseReload
import Rule30.ForwardLoomBobbinCompare

/-! Both exits of a restored gate can write an arbitrary final
continuation and its rear cursor. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Return.Cycler.Twin.Pulse.Reload
open Action (act below rep)
open HiddenTile.Ivy.Fifo (Word line)
open Drift (Sends)
set_option Elab.async false
set_option maxHeartbeats 2000000
set_option maxRecDepth 6000

def output (a : Bool) (d : Digit) : Tape :=
  ((if a then
  [[1,1,1,3,3,3,3,4,0,0,4,2,1,4,0,0,1,4,0,3,1,1,1,2,1,1,1,4,1],
   [1,1,1,2,2,3,3,3,3,4,0,0,4,2,1,4,1,1,4,3,3,3,1,0,0,0,3,3,0,0,3],
   [3,3,1,1,1,4,0,1,0,0,0,0,3,3,1,1,4,0,0,4,0,0,0,3,1,1,1],
   [3,3,1,1,3,4,3,4,0,4,0,0,3,1,1,1,2,2,2,1,1,1,4,1,1,1,1,2,1,1],
   [1,1,1,2,1,1,3,3,1,1,3,4,3,4,0,4,0,0,3,1,1,1,2,2,2,1,1,1,4,1]]
  else
  [[1,1,1,1,3,3,1,3,3,1,3,3,4,3,4,0,0,0,1,1,0,2,0,0,0,0,1,1,0,0,0,3,3,0,0,0,3],
   [1,1,1,2,2,2,2,1,1,1,3,3,1,3,3,1,1,1,1,0,0,0,0,3,1,1,1,1,2,1,1,1,4,1],
   [1,1,1,4,1,1,3,3,1,1,3,3,1,1,1,4,3,3,3,0,0,0,3,3,0,0,0,3],
   [3,3,1,1,3,4,3,4,3,1,3,3,1,2,1,1,0,0,0,3,3,4,3,1,1,4,1,1,1,1,2,2,2,1,1],
   [1,1,1,2,2,4,3,4,3,1,1,1,0,0,0,1,1,1,1,4,1,1,1,0,0,3,3,1,1,1,1,0,0,0,3,1]]) : List Tape)[d.val]!

theorem emits (b a : Bool) (d : Digit) :
    Sends (path b 1) (output a d) (path b 1) (if b=a then [d] else []) := by
  apply Reel.sound
  decide +revert +kernel

theorem writes (b a : Bool) (w : Tape) :
    Sends (path b 1) (w.flatMap (output a)) (path b 1) (if b=a then w else []) := by
  induction w with
  | nil =>
    rw [ite_self]
    exact Sends.empty _
  | cons d w ih =>
    have g := (emits b a d).join ih
    cases b <;> cases a <;> simpa using g

def words (f : Bool → State) :=
  (f false).ones.flatMap (output false) ++ (f true).ones.flatMap (output true)

def displacement (f : Bool → State) : Pair := fun b => distance 1 (f b).write

def release (f : Bool → State) := words f ++ shifts (displacement f)

theorem produce (b : Bool) (f : Bool → State) :
    Sends (path b 1) (words f) (path b 1) (f b).ones := by
  have h := (writes b false (f false).ones).join (writes b true (f true).ones)
  cases b <;> simpa [words] using h

theorem exitGate {n : Nat} {b : Bool} (a : armed n b) (f : Bool → State) :
    turns (frame n (release f)) 5=f b := by
  have h := (produce b f).join (steer b (displacement f))
  rw [displacement,Drift.arrive,List.append_nil] at h
  exact finish a h

/-- The endpoint is an actual count, including its unbounded high part. -/
inductive Reads : Nat → List Pair → Nat → Prop where
  | empty (n : Nat) : Reads n [] n
  | next {n m : Nat} {b : Bool} {x : Pair} {xs : List Pair}
      (h : armed n b) (g : Reads (x b) xs m) : Reads n (x::xs) m

def stack (v : Tape) : List Pair → Tape
  | [] => v
  | x::xs => gate x (stack v xs)

theorem stackAppend (v : Tape) (xs ys : List Pair) :
    stack v (xs++ys)=stack (stack v ys) xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => rw [List.cons_append,stack,ih,stack]

theorem follow {n m : Nat} {xs : List Pair} (h : Reads n xs m) (v : Tape) :
    turns (frame n (stack v xs)) (5*xs.length)=frame m v := by
  induction h with
  | empty => rfl
  | next a _ ih =>
    rw [stack,List.length_cons,Nat.mul_succ,Nat.add_comm,turns.add,reload a]
    exact ih

def literal (xs : List Pair) (f : Bool → State) :=
  Energy.literal 1 (stack (release f) xs)

theorem loaded (xs : List Pair) (f : Bool → State) :
    scan 0 (literal xs f)=frame 0 (stack (release f) xs) := by
  rw [literal,Energy.install,frame,show rep token 0=[] from rfl,List.append_nil]
  rfl

theorem checkpoint {m : Nat} {xs : List Pair} (h : Reads 0 xs m)
    (ys : List Pair) (f : Bool → State) :
    let w := literal (xs++ys) f
    read w (stamp w (5*xs.length))=frame m (stack (release f) ys) := by
  dsimp only
  rw [Fifo.exact,loaded,stackAppend,follow h]

theorem deliver {m : Nat} {xs : List Pair} {b : Bool}
    (h : Reads 0 xs m) (a : armed m b) (f : Bool → State) :
    turns (scan 0 (literal xs f)) (5*xs.length+5)=f b := by
  rw [loaded,turns.add,follow h,exitGate a]

theorem continues {m : Nat} {xs : List Pair} {b : Bool}
    (h : Reads 0 xs m) (a : armed m b) (f : Bool → State) (j : Nat) :
    let w := literal xs f
    read w (stamp w (5*xs.length+5+j))=turns (f b) j := by
  dsimp only
  rw [Fifo.exact,turns.add,deliver h a]

theorem raw {m : Nat} {xs : List Pair} {b : Bool}
    (h : Reads 0 xs m) (a : armed m b) (f : Bool → State) (j : Nat) :
    let w := literal xs f
    line source w (stamp w (5*xs.length+5+j+1))=children (turns (f b) j).ones := by
  dsimp only
  rw [stamp,produced,continues h a]

theorem empties {m : Nat} {xs : List Pair} {b : Bool}
    (h : Reads 0 xs m) (a : armed m b) (f : Bool → State) :
    (∃t,line source (literal xs f) t=[]) ↔ drains (f b) := by
  rw [Fifo.halt,Depth.drop _ (5*xs.length+5),deliver h a]

/-- Every five-sweep branch has an exponential storage cost in
this compiler if a nonempty terminal word is requested. -/
theorem expanded (v : Tape) : 20*v.length≤(v.flatMap image).length := by
  induction v with
  | nil => exact Nat.le_refl _
  | cons d v ih =>
    have h : 20≤(image d).length := by exact (show ∀r : Digit,20≤(image r).length by decide) d
    rw [List.length_cons,List.flatMap_cons,List.length_append]
    omega

theorem cost (v : Tape) (xs : List Pair) :
    20^xs.length*v.length≤(stack v xs).length := by
  induction xs with
  | nil => simp [stack]
  | cons x xs ih =>
    have h := Nat.le_trans (Nat.mul_le_mul_left 20 ih) (expanded (stack v xs))
    rw [List.length_cons,Nat.pow_succ,Nat.mul_comm _ 20,Nat.mul_assoc,stack,gate,
      List.length_append,List.length_append]
    omega

end Rule30.ForwardLoom.Bobbin.Fifo.Return.Cycler.Twin.Pulse.Reload
