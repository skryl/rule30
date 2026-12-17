import Rule30.TwoCM

/-! A computable family of equivalent CM2 instances. One extra unit
of the X register is consumed by a new first instruction. Every old
branch address and the old entry point are displaced by one. -/
namespace Rule30.TrackQuorum.DFA.Pad
open Two.CM
set_option Elab.async false
set_option maxRecDepth 4096
set_option maxHeartbeats 1200000

def move : Op → Op
  | .incX => .incX
  | .incY => .incY
  | .decX j => .decX (j+1)
  | .decY j => .decY (j+1)

def prepend (p : Table) (j : Nat) : Table := .decX (j+1)::p.map move

def old (s : State) : State := ⟨s.pc+1,s.x,s.y⟩

def enter (s : State) : State := ⟨0,s.x+1,s.y⟩

theorem first (p : Table) (s : State) : next (prepend p s.pc) (enter s)=old s := by
  simp [prepend,enter,old,next]

theorem displaced (p : Table) (s : State) (j : Nat) :
    next (prepend p j) (old s)=old (next p s) := by
  simp only [old,next,prepend,List.getElem?_cons_succ,List.getElem?_map]
  cases p[s.pc]? with
  | none => rfl
  | some op => cases op <;> simp [move] <;> split <;> rfl

theorem run (p : Table) (s : State) (j n : Nat) :
    iterateSource (next (prepend p j)) (old s) n=old (iterateSource (next p) s n) := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih => rw [iterateSource,iterateSource,displaced,ih]

theorem same (p : Table) (s : State) (j : Nat) :
    Terminates (prepend p j) (old s) ↔ Terminates p s := by
  rw [←partialRun,←partialRun]
  apply exists_congr
  intro n
  rw [run]
  simp [finished,old,prepend]

theorem one (p : Table) (s : State) :
    Terminates (prepend p s.pc) (enter s) ↔ Terminates p s := by
  rw [←same p s s.pc,←first]
  constructor
  · intro h
    cases h with
    | stop a => simp [enter,prepend] at a
    | go _ a => exact a
  exact fun h => .go (by simp [enter,prepend]) h

def pad (p : Table) (s : State) : Nat → Table × State
  | 0 => (p,s)
  | n+1 =>
    let z := pad p s n
    (prepend z.1 z.2.pc,enter z.2)

theorem amount (p : Table) (s : State) (k : Nat) :
    (pad p s k).2.x=s.x+k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [pad];simp only [enter,ih];omega

theorem identical (p : Table) (s : State) (k : Nat) :
    Terminates (pad p s k).1 (pad p s k).2 ↔ Terminates p s := by
  induction k with
  | zero => rfl
  | succ k ih => exact (one _ _).trans ih

end Rule30.TrackQuorum.DFA.Pad
