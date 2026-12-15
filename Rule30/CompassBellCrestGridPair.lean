import Rule30.CompassBellCrestGridBase

/-!
Erasing padding commutes with one comparison pass. Even on
the reflected side, all transitions are fixed binary appendants.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Bell.Crest.Scan.Split.Grid
open Pulse (Word)

abbrev Slots := List (Option Bool)
def mirror (b : Bool) := if b then W else V
def pair : Slots → Word
  | [] => []
  | none::u => pair u++N
  | some b::u => symbol b++pair u++mirror b

def half : Bool → Slots → Slots
  | _,[] => []
  | p,none::u => none::half p u
  | p,some b::u => (if p=b then some b else none)::half (!p) u

def erase : Slots → Word
  | [] => []
  | none::u => erase u
  | some b::u => b::erase u

theorem commutes (p : Bool) (u : Slots) : erase (half p u)=Split.half p (erase u) := by
  induction u generalizing p with
  | nil => rfl
  | cons x u ih =>
    cases x with
    | none => exact ih p
    | some b =>
      change _=Split.half p (b::erase u)
      rw [half,Split.half]
      split <;> rw [erase,ih]

theorem length (p : Bool) (u : Slots) : (half p u).length=u.length := by
  induction u generalizing p with
  | nil => rfl
  | cons x u ih => cases x <;> rw [half,List.length_cons,ih,List.length_cons]

theorem pairSize (u : Slots) : (pair u).length=36*u.length := by
  induction u with
  | nil => rfl
  | cons x u ih =>
    cases x with
    | none =>
      rw [pair,List.length_append,ih,show N.length=36 from rfl,List.length_cons];omega
    | some b =>
      have e : (symbol b).length=18 ∧ (mirror b).length=18 := by cases b <;> decide
      rw [pair,List.length_append,List.length_append,ih,e.1,e.2,List.length_cons];omega

theorem keep (p : Bool) : Block (phase p) (phase p) N N := by
  cases p <;> unfold Block <;> decide +kernel

theorem front (p b : Bool) :
    Block (phase p) (phase (!p)) (symbol b) (if p=b then symbol b else []) := by
  cases p <;> cases b <;> unfold Block <;> decide +kernel

theorem back (p b : Bool) :
    Block (phase (!p)) (phase p) (mirror b) (if p=b then mirror b else N) := by
  cases p <;> cases b <;> unfold Block <;> decide +kernel

theorem mirrored (p : Bool) (u : Slots) :
    Block (phase p) (phase p) (pair u) (pair (half p u)) := by
  induction u generalizing p with
  | nil => exact stay _
  | cons x u ih =>
    cases x with
    | none => exact (ih p).append (keep p)
    | some b =>
      have e := ((front p b).append (ih (!p))).append (back p b)
      rw [half]
      split
      · next g => rw [if_pos g,if_pos g] at e;exact e
      next g => rw [if_neg g,if_neg g,List.nil_append] at e;exact e

theorem gone (u : Slots) (e : erase u=[]) : Block middle middle (pair u) [] := by
  induction u with
  | nil => exact stay _
  | cons x u ih =>
    cases x with
    | none => exact (ih e).append (show Block middle middle N [] by unfold Block;decide +kernel)
    | some => rw [erase] at e;contradiction

theorem single (u : Slots) (e : erase u=[false]) : ∃ v,pair u=D++v := by
  induction u with
  | nil => contradiction
  | cons x u ih =>
    cases x with
    | none =>
      obtain ⟨v,h⟩ := ih e
      exact ⟨v++N,by rw [pair,h,List.append_assoc]⟩
    | some b =>
      rw [erase,List.cons.injEq] at e
      exact ⟨pair u++mirror b,by rw [pair,List.append_assoc,e.1];rfl⟩

end Rule30.Rotor.Front.Pair.Compass.Bell.Crest.Scan.Split.Grid
