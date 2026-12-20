import Rule30.GridRevisitVisitQuadPulseRecall

/-!
A live test under a regular 96-tick countdown. Each of three receiver words recurs under eight pulses, emits one standard marker for a waiting pulse, and the other for a low terminal. There is a common prelude and the rest of the western tape is unrestricted.
-/
namespace Rule30.Grid.Revisit.Visit
open RingScan Carry
open ForwardLoom.Bobbin.Relay
open Rail Profile Fifteen Branch Pick Short Twin Growth
open Shadow.Control Counter
open TwentyThree.ArrayBit.Parallel Field Saturate
open TwentyThree.ArrayBit.Parallel.Ripple (history)
open Arithmetic (Unitriangular Transform)
set_option maxHeartbeats 13000000
set_option maxRecDepth 8000
set_option Elab.async false

namespace Quad.Pulse.Beat
open Twin.Stage
open Field.Link

inductive Mode where
  | rise
  | fall
  | long
deriving DecidableEq, Repr

def offset : Mode → Nat
  | .rise => 12
  | .fall => 14
  | .long => 18
def width (p : Mode) := offset p+2
def word : Mode → Nat
  | .rise => 0x1b30
  | .fall => 0x17a3
  | .long => 0x2da8
def lead : Mode → Trace
  | .rise => (digits "122012120").reverse
  | .fall => (digits "01220122120").reverse
  | .long => (digits "0002020012120").reverse
def wait (p : Mode) := (lead p).length
def emit (p : Mode) (empty : Bool) := if p=.rise then empty else !empty

def front : Mode → Trace
  | .rise => digits "122012120200202012221212002020202021202020122021212212020012200020201220122000000202021222120012"
  | .fall => digits "012201221202002122000202122220122221212122121220002021222212012220122012200212020021221201220122"
  | .long => digits "000202001212020021220002020122202121222012201212121220212122202122121212202021212220212121212122"
def cycle (p : Mode) := (front p).drop (wait p) ++ (lead p).reverse

def Header (p : Mode) (x : Tape) (n : Nat) := Window x n (width p) (word p).testBit
def prior (v : Bool) := if v then Field.register false else history.reverse

theorem check (p : Mode) (v : Bool) :
    examine (offset p) (word p) [] (prior v)
      ((lead p).reverse ++ Field.register (emit p v))=true := by
  cases p <;> cases v <;> decide +kernel

theorem ongoing (p : Mode) :
    examine (offset p) (word p) [] (Field.stack 8).reverse (front p)=true := by
  cases p <;> decide +kernel

theorem returned (p : Mode) :
    Repeat.manyBits (Field.stack 8) (word p) % 2^width p=word p := by
  cases p <;> decide +kernel

variable {x : Tape} {n k : Nat} {p : Mode}

theorem start (hn : 2≤n) (a : Running x n k false) (e : Header p x n) :
    trace (steps x (wait p)) (n+width p) (wait p)=lead p ∧
    Running (steps x (wait p)) (n+width p) 0 (emit p (k==0)) := by
  have f : Future x n (prior (k==0)) := by
    cases k with
    | zero => exact a.mark.future
    | succ k =>
      rw [Nat.add_comm] at a
      exact a.pulses.split.1.future
  have u := check p (k==0)
  rw [past_irrelevant (by unfold prior;split <;> decide : 4≤(prior (k==0)).length) _ _ _
    (trace x n 4)] at u
  obtain ⟨y,z⟩ := Live.split (examine_ok (l:=offset p) hn e rfl f u)
  exact ⟨y,rfl,⟨z⟩⟩

theorem step (hn : 2≤n) (a : Running x n (8+k) false) (e : Header p x n) :
    Header p (steps x 96) n ∧ Future x (n+width p) (front p) := by
  have t : trace (steps x 96) n 96=Field.stack 8 := a.pulses.split.1
  have u := ongoing p
  rw [past_irrelevant (by decide : 4≤(Field.stack 8).reverse.length) _ _ _ (trace x n 4)] at u
  refine ⟨?_,examine_ok (l:=offset p) hn e rfl a.pulses.split.1.future u⟩
  intro j l
  change drop (steps x 96) n j=_
  have z := fillLocalMany (x:=drop x n) (y:=(word p).testBit) e (Field.stack 8) j l
  rw [Repeat.before,t,z,Repeat.many_ok]
  have g := congrArg (fun i : Nat => i.testBit j) (returned p)
  dsimp only at g
  rw [Nat.testBit_mod_two_pow,decide_eq_true l,Bool.true_and] at g
  exact g

end Quad.Pulse.Beat

end Rule30.Grid.Revisit.Visit
