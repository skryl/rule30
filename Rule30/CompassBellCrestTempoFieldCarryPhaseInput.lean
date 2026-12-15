import Rule30.CompassBellCrestTempoFieldCarryPhaseGrow

/-! Each binary data block supplies one operand. The initial field
contains no selectors, intermediate phases, command dates or verdict.
The leading copies depend only on input length and reserve enough
Rule 30 time for the first pass even on very long input words. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Carry.Phase
open Pulse (Word)

def toggle (b : Bool) : Card := ⟨6,b⟩
def last : Card := ⟨8,true⟩
def copy : Card := ⟨12,false⟩
def padding (w : Word) := List.replicate (w.length/128) copy
def cards (w : Word) := w.map toggle
def leading (w u : Word) := padding w++cards u
def remaining (v : Word) := cards v++[last]
def deck (w : Word) := padding w++remaining w
def installer : Compiler := fun w => (deck w,false)
def seed (w : Word) := (code installer).row w
def deadline (w : Word) := dateAt (deck w).length

theorem evalAppend (u v : List Card) (a : Bool) :
    eval (u++v) a=eval v (eval u a) := by
  induction u generalizing a with
  | nil => rfl
  | cons c u ih => rw [List.cons_append,eval,eval,ih]

theorem zero (w : Word) : eval (padding w) false=false := by
  unfold padding
  generalize w.length/128=n
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ,eval,show copy.output false=false by decide]
    exact ih

theorem xor (a b : Bool) : (toggle b).output a=(a^^b) := by
  cases a <;> cases b <;> decide

theorem test (a : Bool) : last.output a=a := by cases a <;> decide

theorem fold (w : Word) (a : Bool) : eval (cards w) a=(a^^parity w) := by
  induction w generalizing a with
  | nil => simp [cards,eval,parity]
  | cons b w ih =>
    rw [cards,List.map_cons,eval,xor,←cards,ih,parity,Bool.xor_assoc]

theorem led (w u : Word) : eval (leading w u) false=parity u := by
  rw [leading,evalAppend,zero,fold,Bool.false_xor]

theorem left (v : Word) (a : Bool) : eval (remaining v) a=(a^^parity v) := by
  rw [remaining,evalAppend,eval,test,eval,fold]

theorem answer (w : Word) : eval (deck w) false=parity w := by
  rw [deck,evalAppend,zero,left,Bool.false_xor]

theorem count (w : Word) : (deck w).length=w.length/128+w.length+1 := by
  simp only [deck,padding,remaining,cards,List.length_append,List.length_replicate,
    List.length_map,List.length_cons,List.length_nil]
  omega

theorem physical (w : Word) : Ready (seed w) (deck w).length (deck w) false :=
  runs installer w

theorem clock (w : Word) :
    FieldBeat.clock (FieldBeat.column (seed w)) (deadline w) (parity w) := by
  rw [←answer]
  exact (physical w).clock

theorem alarm (w : Word) (i : Nat) :
    Column.Heartbeat.breaks (seed w) i ↔
      Halts CTS.next target.marked (start w) ∧ i=deadline w := by
  rw [marked,(physical w).alarm,answer]
  rfl

theorem decompose (u v : Word) (b : Bool) :
    deck (u++b::v)=leading (u++b::v) u++toggle b::remaining v := by
  simp [deck,leading,remaining,cards]

theorem endDeck (w : Word) : deck w=leading w w++[last] := by
  simp [deck,leading,remaining]

theorem dataReady (u v : Word) (b : Bool) :
    let w := u++b::v
    Ready (seed w) (deck w).length (leading w u++toggle b::remaining v) false := by
  dsimp only
  rw [←decompose]
  exact physical _

theorem endReady (w : Word) :
    Ready (seed w) (deck w).length (leading w w++[last]) false := by
  rw [←endDeck]
  exact physical _

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Carry.Phase
