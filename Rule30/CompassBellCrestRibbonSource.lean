import Rule30.CompassBellCrestRibbonTail

/-!
One pass records every initial phase-one input at its own site.
A second pass retains a token for a one in any other position.
This is a finite-state transformation specific to the table.
A single raw phase-one hit takes priority over all generated pairs.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Bell.Crest.Scan.Ribbon
open Pulse (Word)

def direct : Word → Slots
  | _::y::_::w => (y,true)::direct w
  | [_,y] => [(y,true)]
  | _ => []

def strip : Word → Word
  | x::_::z::w => tokens x z ++ strip w
  | [x,_] => single x
  | [x] => single x
  | [] => []

def layout (w : Word) : Slots :=
  direct w ++ pairs (align (w.length%3) (strip w))

private theorem inductionOn (w es : Word) :
    Outcome (w++feed es) (direct w++pairs (align (w.length%3) (es++strip w))) := by
  match w with
  | [] => simpa [direct,strip,align] using generated es
  | [x] => exact one x es
  | [x,y] => exact two x y es
  | x::y::z::w =>
    rw [strip,direct,List.length_cons,List.length_cons,List.length_cons,
        show (w.length+1+1+1)%3=w.length%3 by omega,←List.append_assoc es]
    cases y with
    | true => exact hit (front x _) (by decide)
    | false =>
      have q := triple x z (w++feed es)
      rw [List.append_assoc,←feedMore] at q
      exact q.shift (inductionOn w (es++tokens x z))

theorem all (w : Word) : Outcome w (layout w) := by
  have h := inductionOn w []
  rwa [show feed []=[] by rfl,List.append_nil,List.nil_append] at h

theorem count (w : Word) :
    (direct w).length=(w.length+1)/3 ∧ (strip w).length≤(2*w.length+2)/3 := by
  match w with
  | [] => decide
  | [x] => cases x <;> decide
  | [x,y] => cases x <;> cases y <;> decide
  | x::y::z::w =>
    have g := count w
    have e : (tokens x z).length≤2 := by cases x <;> cases z <;> decide
    rw [direct,strip,List.length_append,List.length_cons,List.length_cons,List.length_cons,
      List.length_cons]
    omega

theorem width (w : Word) : (layout w).length≤w.length+2 := by
  have e := count w
  have b (j : Nat) (es : Word) : (align j es).length≤es.length+2 := by
    match j with
    | 0 => simp [align]
    | 1 => simp [align]
    | _+2 =>
      match es with
      | [] => simp [align,following]
      | true::es => simp [align,following]
      | false::es => simp [align,following]
  have z := b (w.length%3) (strip w)
  rw [layout,List.length_append,pairCount]
  omega

end Rule30.Rotor.Front.Pair.Compass.Bell.Crest.Scan.Ribbon
