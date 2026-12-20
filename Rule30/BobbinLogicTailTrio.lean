import Rule30.BobbinLogicTailFactorCall
import Rule30.BobbinLogicReturnCallsAgesDirectForm

/-! A seven-sweep selector for three distinct entering phases.
The first six sweeps release a short word chosen by the phase.
The last sweep consumes its threes to control a single emission. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls.Tail.Trio
open Drift (Sends)
open Ages.Fold (spell spells translate)
set_option Elab.async false
set_option maxRecDepth 25000
set_option maxHeartbeats 4000000

abbrev Site := Fin 3
abbrev Opcode := Fin 6

def stem (i : Site) : Tape :=
  match i.val with
  | 0 => [0,1,4,4,3,2]
  | 1 => [1,1,2,3,3,0]
  | _ => [2,2,3,0,1,0]

def pulse (i : Site) := stem i ++ [0]

def packet (i : Opcode) : Tape :=
  match i.val with
  | 0 => [1,1,0,0,1,1,1,0,0,1,1,1,1,4,4,0,1,0,0,0,1,1,0,0,0,0,1,1,1,0,0,0,1,1,1,0,0,1,1,0,0,0,1,1,1,0,0,0,1,1,1,1,4,1,1,0,0,0,0,4,0,1,1,1,1,2,1,2,2,1,1,1,0,0,0,0,1,1,1,1,2,1,1,1,1,0,0,1,1,0,0,0,1,1,1,0,0,0,1,1,1,0,0,0,1,1,2,0,1,1,1,0,1,4,1,0,1,1,0,0,0,1,1,1]
  | 1 => [1,1,0,0,1,1,1,0,0,1,1,1,1,4,4,1,1,1,0,1,1,1,0,0,0,0,1,1,1,1,0,0,0,0,1,1,1,4,4,0,1,0,1,1,0,0,0,0,1,2,1,1,1,1,0,1,2,2,1,1,0,0,0,0,2,1,1,0,0,0,1,1,1,0,0,1,1,1,1,4,1,1,1,4,1,1,1,0,0,1,1,1,1,4,1,0,0,1,1,1,1,4,1,0,0,2,1,0,1,1,1,1,0,0,0,1,0,0,1,1,1,4,1,0,1,4,1,0,1,1,0,0,0,1,1,1]
  | 2 => [1,1,0,0,1,1,1,0,0,1,1,1,1,4,4,0,1,0,0,0,1,1,0,0,0,0,1,1,1,0,0,0,1,1,1,0,0,1,1,0,0,0,1,1,1,0,0,0,1,1,1,1,0,0,1,1,1,1,4,1,1,0,0,0,0,1,1,1,1,4,0,1,1,1,0,0,0,0,1,1,1,2,2,3,2,0,0,0,0,3,0,0,0,0,1,1,1,3,3,3,0,2,1,1,1,4,1,0,0,0,1,1,4,4,1,0,0,0,1,1,2,0,1,1,1,0,1,4,1,0,1,1,0,0,0,1,1,1]
  | 3 => [1,1,0,0,1,1,1,0,0,1,1,1,1,4,0,1,0,0,0,0,1,0,1,1,1,4,1,1,1,0,0,0,2,1,2,2,1,1,1,1,0,0,0,1,1,1,0,0,3,0,0,0,0,3,0,0,1,1,1,0,0,0,1,3,1,3,0,0,0,0,1,0,3,0,2,1,1,1,0,0,1,0,0,0,1,1,1,1,4,1,1,1,1,0,0,0,1,1,1,1,4,4,1,0,0,0,1,1,2,0,1,1,1,0,1,4,1,0,1,1,0,0,0,1,1,1]
  | 4 => [1,1,0,0,1,1,1,0,0,1,1,1,1,4,4,1,0,0,0,1,1,1,0,0,1,1,0,1,1,1,1,0,0,1,1,1,1,0,0,0,0,3,3,2,2,0,0,1,4,0,0,0,0,2,1,0,0,0,1,1,1,0,0,1,1,0,0,0,1,1,1,0,0,0,1,4,1,1,3,3,0,3,0,2,1,4,1,0,0,0,0,1,1,1,1,4,1,0,0,2,1,0,1,1,1,1,0,0,0,1,0,0,1,1,1,4,1,0,1,4,1,0,1,1,0,0,0,1,1,1]
  | _ => [1,1,0,0,1,1,1,0,0,1,1,1,1,4,4,1,1,1,0,1,1,1,0,0,0,0,1,1,1,4,0,0,4,0,0,1,1,1,1,0,0,0,0,1,0,0,0,0,3,3,0,0,1,0,0,1,1,1,1,0,0,0,1,1,1,3,3,4,1,1,1,4,0,1,1,1,4,2,1,2,2,0,0,0,0,3,1,1,1,1,0,0,2,1,1,3,0,0,3,3,3,3,1,0,0,0,1,1,1,0,0,2,1,1,0,1,1,1,0,1,4,1,0,1,1,0,0,0,1,1,1]

def short (i : Opcode) (j : Site) : Tape :=
  match i.val,j.val with
  | 0,0 => [3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3]
  | 0,1 => [3,3,3,3,3,3,3,3,3,3,3]
  | 0,_ => [3,3,3,3,3,3,3]
  | 1,0 => [3,3,3,3,3,3,3,3,3,3,3,3]
  | 1,1 => [3,3,3,3,3,3,3,3,3,3]
  | 1,_ => [3,3,3]
  | 2,0 => [3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3]
  | 2,1 => [3,3,3,3,3,3,3,3,3,3,3]
  | 2,_ => [3]
  | 3,0 => [3,3,3,2,3,3,3,3,3,3]
  | 3,1 => [3,3,3,3,3,3,3,3,3,3,3,3,3,3]
  | 3,_ => [3]
  | 4,0 => [3,3,3,3,3,3,3,3,3,3,3,3]
  | 4,1 => [3,3,3,3,3,3,3,3,3,3,1,3,3,3,3,3,3,3]
  | 4,_ => [3,3,3,3]
  | _,0 => [3,3,3,3,3,3,3,3,3,3,3]
  | _,1 => [3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3]
  | _,_ => [0]

def piece (k : Opcode) := spell 0 (packet k)

theorem emits (k : Opcode) (j : Site) :
    Sends (stem j) (piece k) (stem j) (short k j) := by
  have h : (stem j).headD 0 :: (stem j).tail=stem j := by decide +revert
  have z : Sends [(stem j).headD 0] (piece k) [(stem j).headD 0]
      (Normal.move ((stem j).headD 0) (packet k)) := by
    unfold piece Sends
    rw [Action.act,Action.below,translate,Ages.Fold.root,Ages.Fold.image,spells]
    simp [Action.act,Action.below]
  have w : Sends (stem j).tail (Normal.move ((stem j).headD 0) (packet k))
      (stem j).tail (short k j) := by
    clear h z
    apply Reel.sound
    decide +revert +kernel
  have u := z.thenRun w
  rw [List.singleton_append,h] at u
  exact u

def deploy (ks : List Opcode) := ks.flatMap piece
def response (ks : List Opcode) (i : Site) := ks.flatMap (fun k => short k i)

theorem launch (ks : List Opcode) (j : Site) :
    Sends (stem j) (deploy ks) (stem j) (response ks j) := by
  induction ks with
  | nil => exact Sends.empty _
  | cons k ks ih => exact (emits k j).join ih

theorem ready (ks : List Opcode) (j : Site) (p q : Digit) (v : Tape)
    (h : Reel.check [p] (response ks j) [q] v=true) :
    Sends (stem j ++ [p]) (deploy ks) (stem j ++ [q]) v :=
  (launch ks j).thenRun (Reel.sound h)

def single (i : Site) (j : Digit) : List Opcode :=
  match i.val,j.val with
  | 0,0 => [0,0,0,3,2,2,2]
  | 0,1 => [0,3,0,0,2,2,2]
  | 0,2 => [0,0,0,0,3,0,0,0,0,2,2,2]
  | 0,3 => [0,0,3,0,2,2,2]
  | 0,_ => [3,0,0,0,2,2,2]
  | 1,0 => [0,0,2,4,1,1]
  | 1,1 => [0,0,0,2,4,0,0,0,0,1,1]
  | 1,2 => [4,0,0,1,1,2]
  | 1,3 => [2,4,0,0,1,1]
  | 1,_ => [0,2,4,0,1,1]
  | _,0 => [5,0,0,0,0,1,1,1,2,2,2]
  | _,1 => [2,5,0,0,0,0,1,1,1,2,2]
  | _,2 => [2,2,5,0,0,0,0,1,1,1,2]
  | _,3 => [2,2,2,5,0,0,0,0,1,1,1]
  | _,_ => [1,2,5,0,0,0,0,1,1,2,2]

theorem one (i j : Site) (d : Digit) :
    Sends (pulse j) (deploy (single i d)) (pulse j) (if i=j then [d] else []) := by
  apply ready
  decide +revert +kernel

def program (i : Site) (w : Tape) := w.flatMap fun d => deploy (single i d)

theorem active (i : Site) (w : Tape) :
    Sends (pulse i) (program i w) (pulse i) w := by
  induction w with
  | nil => exact Sends.empty _
  | cons d w ih =>
    have h := one i i d
    rw [if_pos rfl] at h
    exact h.join ih

theorem quiet {i j : Site} (h : i≠j) (w : Tape) :
    Sends (pulse j) (program i w) (pulse j) [] := by
  induction w with
  | nil => exact Sends.empty _
  | cons d w ih =>
    have z := one i j d
    rw [if_neg h] at z
    exact z.join ih

def select (f : Site → Tape) := program 0 (f 0) ++ program 1 (f 1) ++ program 2 (f 2)

theorem choose (i : Site) (f : Site → Tape) :
    Sends (pulse i) (select f) (pulse i) (f i) := by
  have z : i=0 ∨ i=1 ∨ i=2 := by decide +revert
  rcases z with rfl|rfl|rfl
  · have h := ((active 0 (f 0)).join (quiet (i:=1) (by decide) (f 1))).join
      (quiet (i:=2) (by decide) (f 2))
    simpa only [select,List.append_nil] using h
  · have h := ((quiet (i:=0) (by decide : (0:Site)≠1) (f 0)).join (active 1 (f 1))).join
      (quiet (i:=2) (by decide) (f 2))
    simpa only [select,List.nil_append,List.append_nil] using h
  exact ((quiet (i:=0) (by decide : (0:Site)≠2) (f 0)).join
    (quiet (i:=1) (by decide) (f 1))).join (active 2 (f 2))

end Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls.Tail.Trio
