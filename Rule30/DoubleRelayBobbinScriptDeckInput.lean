import Rule30.DoubleRelayBobbinScriptDeckLaw

/-! The script consumes exactly one slot in each bank per bit. All initial counters and all script lengths share a common finite table. -/
namespace Rule30.DoubleRelay.Bobbin.Script.Deck
open Track (Kind Controller Ready kind count sweep)
open Weave.Counter (Move Path Safe)
set_option Elab.async false

open Track.Script (encode padded)
variable {Q : Type}

def slots (side : Bool) (bits : List Bool) : Bank :=
  bits.map fun b => .bit side b b

def digits (d : Axis) (n : Nat) : Bank := List.replicate (2^n) (.reg (some d))

def bank (side : Bool) (s : Config Q) : Bank :=
  digits .X s.x ++ digits .Y s.y ++ digits .Z s.z ++ slots side (encode s.tape)

def input (s : Config Q) := load s.pc (bank false s) (bank true s)

theorem marks_digits (x d : Axis) (n : Nat) :
    marks (some x) (digits d n)=if x=d then 2^n else 0 := by
  unfold digits
  generalize 2^n=k
  induction k with
  | zero => simp [marks]
  | succ k ih =>
    rw [List.replicate_succ,marks_cons,ih]
    by_cases e : x=d
    · subst x;simp [hit]
    simp [hit,e,Ne.symm e]

theorem marks_slots (d : Axis) (side : Bool) (bits : List Bool) :
    marks (some d) (slots side bits)=0 := by
  induction bits with
  | nil => rfl
  | cons b bs ih => rw [slots,List.map_cons,←slots,marks_cons,ih];rfl

theorem tape_slots (side : Bool) (bits : List Bool) :
    Tape side (slots side bits) bits bits := by
  induction bits with
  | nil => exact .nil
  | cons b bs ih => exact .bit _ _ ih

theorem Tape.add {side : Bool} {bs cs : List Bool} {u : Bank}
    (h : Tape side u bs cs) (a : Option Axis) (k : Nat) :
    Tape side (List.replicate k (.reg a) ++ u) bs cs := by
  induction k with
  | zero => exact h
  | succ k ih => rw [List.replicate_succ,List.cons_append];exact .reg _ ih

theorem fit (side : Bool) (s : Config Q) : Fit s.tape s 0 side (bank side s) := by
  constructor
  · intro d
    simp only [bank,marks_append,marks_digits,marks_slots]
    cases d <;> simp [value]
  rw [bank,List.append_assoc,List.append_assoc]
  exact (((tape_slots _ _).add _ _).add _ _).add _ _

theorem loaded (s : Config Q) : Holds s.tape s (input s) :=
  ⟨0,_,_,fit false s,fit true s,rfl⟩

theorem present (s : Config Q) : input s≠[] := occupied (loaded s)

theorem length_input (s : Config Q) :
    (input s).length=2*(2^s.x+2^s.y+2^s.z+s.tape.length)+1 := by
  simp only [input,load,bank,slots,digits,List.length_append,List.length_map,
    List.length_replicate,List.length_cons,Track.Script.length_encode]
  omega

end Rule30.DoubleRelay.Bobbin.Script.Deck
