import Rule30.ComplexityBinaryLow

/-!
A ten-field record has separate data and enable pins. Disabled records
act as the identity on all five states for either data bit. Enabled
records generate the four operations of the quantified formula compiler.
-/
namespace Rule30.Succinct.Complex
open ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel.Field.Pair.Prime
open Complexity Complexity.Packed Complexity.Packed.Binary
open Balanced (Op act exec)
open Balanced.Op
open Actions (Cell)
set_option maxHeartbeats 4600000
set_option maxRecDepth 13000
set_option Elab.async false

abbrev Record := Bool × Bool

def fields (b s : Bool) := [false,false,false,false,b,s,s,s,s,b]

def commands (v : List Record) := v.flatMap fun p => fields p.1 p.2

def active (v : List Record) : List Bool :=
  v.filterMap fun p => if p.2 then some p.1 else none

def enabled (v : List Bool) := v.flatMap fun b => fields b true

theorem total (v : List Record) : (commands v).length=10*v.length := by
  induction v with
  | nil => rfl
  | cons p v ih =>
    rw [commands,List.flatMap_cons,List.length_append,←commands,ih,List.length_cons,
      show (fields p.1 p.2).length=10 from rfl,Nat.mul_succ,Nat.add_comm]

theorem passive (b : Bool) (i : Cell) : Finger.result (fields b false) i=i := by
  cases b <;> decide +revert +kernel

theorem filtered (v : List Record) (i : Cell) :
    Finger.result (commands v) i=Finger.result (enabled (active v)) i := by
  induction v generalizing i with
  | nil => rfl
  | cons p v ih =>
    obtain ⟨b,s⟩ := p
    rw [commands,List.flatMap_cons,Finger.result_append,←commands,ih]
    cases s
    · rw [passive];rfl
    change _=Finger.result (enabled (b::active v)) i
    conv => rhs; rw [enabled,List.flatMap_cons,Finger.result_append]
    rfl

/-- Each digit denotes one enabled record. -/
def spell : Op → List Bool
  | idle => [false,true,false,false,true,false,true,true]
  | A => [false,true,true,false,false,false,false,true]
  | B => [false,true,false,false,false,true,true,true]
  | C => [false,false,true,false,false,true,true,false]

def letters (v : List Op) := v.flatMap spell

theorem letter (a : Op) (i : Cell) :
    Finger.result (enabled (spell a)) (name i)=name (act a i) := by
  cases a <;> decide +revert +kernel

theorem count (w : List Op) : (letters w).length=8*w.length := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    rw [letters,List.flatMap_cons,List.length_append,←letters,ih,List.length_cons,
      show (spell a).length=8 by cases a <;> rfl,Nat.mul_succ,Nat.add_comm]

theorem effect (w : List Op) (i : Cell) :
    Finger.result (enabled (letters w)) (name i)=name (exec w i) := by
  induction w generalizing i with
  | nil => rfl
  | cons a w ih =>
    rw [letters,List.flatMap_cons,enabled,List.flatMap_append,Finger.result_append,
      ←enabled,←enabled,letter,←letters,ih,exec]

variable {v : List Record} {w : List Op} {b : Bool}

theorem label (a : active v=letters w) (h : Holds w b) :
    Finger.result (commands v) 2=if b then 1 else 2 := by
  rw [filtered,a]
  change Finger.result _ (name 2)=_
  rw [effect,h]
  cases b <;> decide +kernel

theorem answer (a : active v=letters w) (h : Holds w b) :
    run (raw (commands v)) (Binary.clock (10*v.length)) 0=b := by
  rw [←total,timed,Finger.result_append,label a h]
  cases b <;> rfl

/-- This second installation includes the usual inverse guard. -/
theorem alarm (a : active v=letters w) (h : Holds w b) :
    Rotor.Cap.detector.eventually (Rotor.Cap.board (commands v)) ↔ b=true := by
  rw [Rotor.Cap.eventually,Rotor.Program.bit,label a h]
  cases b <;> decide

open Symbolic (Move play)
open Pulse.Five (Formula)

theorem quantified {α : Type} [DecidableEq α] (f : Formula α)
    (qs : List (Move α)) (k : Nat)
    (a : active v=letters (Bottom.tape f k qs)) :
    run (raw (commands v)) (Binary.clock (10*v.length)) 0=play f.eval qs (fun _=>false) := by
  have g : Holds (Low.strip f qs) (play f.eval qs (fun _=>false)) :=
    (Low.sheetGood f).full qs ⟨_,Low.sheetSize f⟩ (fun _=>false)
  exact answer a (padded g (Bottom.preserve _ _ _ _))

end Rule30.Succinct.Complex
