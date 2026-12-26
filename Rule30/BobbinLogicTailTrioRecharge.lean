import Rule30.BobbinLogicTailTrioEvent

/-! A recurrent component of the growing marker. Arbitrarily many
copies can recharge from the same histories as the 17-label field.
The repeated component on its own loses its bit in one sweep. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls.Tail.Trio.Hold.Latch.Feedback
open Drift (Sends)
open Action (rep)
open HiddenTile.Ivy.Fifo (Word)
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 2500000

def strip (b : Bool) : Tape := if b then [2,0] else [3,3,2,3,3,3,1]

theorem recharge (b old : Bool) :
    Sends (probe b old) (strip old) (probe b old) (strip b) := by
  apply Reel.sound
  decide +revert +kernel

def row (b : Bool) (k : Nat) := cell b (rep (strip b) k)

theorem rewind (old : Bool) (w : Word) (k : Nat) :
    Sends (w.flatMap inlet) (row old k) (w.flatMap inlet) (row (last old w) k) := by
  apply iterated
  induction w generalizing old with
  | nil => exact ⟨rfl,rfl⟩
  | cons b w ih => exact Sends.thenRun (Scale.copies (recharge b old) k) (ih b)

theorem expand (old b : Bool) (k : Nat) :
    Sends (mode b) (wrapped old (rep (strip old) k))
      (mode b) (row b k) :=
  advance b old (Scale.copies (recharge b old) k)

theorem combined (b : Bool) (k : Nat) :
    Sends (mode b) (wrapped true (rep (strip true) k ++ cold))
      (mode b) (cell b (rep (strip b) k ++ body b)) :=
  advance b true (Sends.join (Scale.copies (recharge b true) k) (grow b))

def block (b : Bool) := west b ++ east b

theorem row_eq (b : Bool) (k : Nat) :
    row b k = rep (block b) (k+1) := by
  have u : west b ++ strip b = block b ++ west b := by cases b <;> rfl
  induction k with
  | zero => cases b <;> rfl
  | succ k ih =>
    change west b ++ (strip b ++ rep (strip b) k) ++ east b =
      block b ++ rep (block b) (k+1)
    rw [←List.append_assoc,u,List.append_assoc,List.append_assoc,←ih]
    simp only [row,cell,List.append_assoc]

def common (i : Digit) : Tape := [i,i+1]

theorem forget (b : Bool) (i : Digit) (k : Nat) :
    Sends [i] (row b k) [i] (rep (common i) (k+1)) := by
  rw [row_eq]
  apply Scale.copies
  clear k
  apply Reel.sound
  decide +revert +kernel

theorem identical (i : Digit) (s : Tape) (k : Nat) :
    Action.act (row true k) (i::s) = Action.act (row false k) (i::s) ∧
    Action.below (row true k) (i::s) = Action.below (row false k) (i::s) := by
  have h (b : Bool) := (forget b i k).thenRun
    (show Sends s (rep (common i) (k+1))
      (Action.act (rep (common i) (k+1)) s) (Action.below (rep (common i) (k+1)) s)
      from ⟨rfl,rfl⟩)
  exact ⟨(h true).1.trans (h false).1.symm,(h true).2.trans (h false).2.symm⟩

/-- Replace the outside pair by two steering words that disappear.
This leaves the cut between copies at a different location. -/
def exposed (k : Nat) :=
  steer base inside [] ++ rep (strip true) k ++ steer inside base []

theorem expose (b : Bool) (k : Nat) :
    Sends (mode b) (exposed k) (mode b) (rep (strip b) k) := by
  have a : Sends (mode b) (steer base inside []) (probe b true) [] :=
    direct b base inside [] (by cases b <;> decide +kernel)
  have z : Sends (probe b true) (steer inside base []) (mode b) [] :=
    direct b inside base [] (by cases b <;> decide +kernel)
  have t := (a.join (Scale.copies (recharge b true) k)).join z
  rw [List.nil_append,List.append_nil] at t
  exact t

def shift (b : Bool) : Nat → Digit
  | 0 => 0
  | k+1 => if b then shift b k else shift b k+1

def piece (b : Bool) (i : Digit) : Tape :=
  if b then [i+2,i] else [i+2]

def output (b : Bool) : Nat → Tape
  | 0 => []
  | k+1 => output b k ++ piece b (shift b k)

theorem discharge (b : Bool) (k : Nat) :
    Sends [0,0] (rep (strip b) k) [0,shift b k] (output b k) := by
  have one (i : Digit) :
      Sends [0,i] (strip b) [0,if b then i else i+1] (piece b i) := by
    apply Reel.sound
    decide +revert +kernel
  induction k with
  | zero => exact ⟨rfl,rfl⟩
  | succ k ih =>
    have e (n : Nat) : rep (strip b) (n+1) = rep (strip b) n ++ strip b := by
      induction n with
      | zero => exact List.append_nil _
      | succ n h =>
        change strip b ++ rep (strip b) (n+1) = (strip b ++ rep (strip b) n) ++ strip b
        rw [List.append_assoc,←h]
    rw [e]
    exact ih.join (one _)

theorem cursor (b : Bool) (k : Nat) :
    turns (board (rep (strip b) k) 0) 2 = (⟨shift b k,output b k⟩ : State) := by
  have t := discharge b k
  have z := Scale.closes (p:=0) (q:=shift b k) (i:=[0,0])
    (a:=rep (strip b) k) (congrArg (List.cons 0) t.1)
  exact z.trans (congrArg (fun v => (⟨shift b k,v⟩ : State)) t.2)

def launch (k : Nat) (b : Bool) :=
  Trio.tape ((one remove).load (exposed k)) (digit (index b))

theorem controlled (k : Nat) (b : Bool) :
    read (launch k b) (stamp (launch k b) 102) = (⟨shift b k,output b k⟩ : State) := by
  have h : Steps (fun _ => remove) 0 (digit (index b)) [b] 0 := by
    cases b
    · exact .step (b:=false) (x:=0) .done
    · exact .step (b:=true) (x:=0) .done
  have g : Sends (trace [b]) (exposed k) (trace [b]) (rep (strip b) k) := by
    rw [show trace [b]=mode b from List.append_nil _]
    exact expose b k
  have u : scan 0 (launch k b) = board ((one remove).load (exposed k)) (digit (index b)) :=
    Energy.install _ _
  rw [Fifo.exact,u,show 102=100+2 from rfl,turns.add,single _ _ h rfl g,cursor]

end Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls.Tail.Trio.Hold.Latch.Feedback
