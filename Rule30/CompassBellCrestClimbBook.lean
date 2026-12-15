import Rule30.CompassBellCrestClimbWalk

/-!
On a silent pass, each complete interior segment expands from
phase zero. The unclosed suffix determines the next starting
phase. All these positions are counted even on a reporting pass.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Bell.Crest.Scan.Climb
open Pulse (Word)
open Rise (expand parity weight)

def interior (xs : List Word) (b : Word) := xs.flatMap closed ++ signs b
def Even (zs : List Int) := ∀ z∈zs,z%2=0

theorem cons (x : Word) (xs : List Word) (b : Word) :
    interior (x::xs) b=closed x++interior xs b := List.append_assoc ..

theorem count (p : Bool) (xs : List Word) (b : Word) :
    (markers (hits (phase p) (interior xs b))).length=xs.length := by
  induction xs generalizing p with
  | nil => exact congrArg List.length (walk p b).2.1
  | cons x xs ih =>
    rw [cons,markerAppend,List.length_append,(complete p x).1,(complete p x).2.1,
      ih,List.length_cons,Nat.add_comm]

theorem evenCons (z : Int) (zs : List Int) :
    Even (z::zs) ↔ z%2=0 ∧ Even zs := by simp [Even]

theorem valid (xs : List Word) (b : Word) :
    No (phase false) (interior xs b) ↔ Even (xs.map weight) := by
  induction xs with
  | nil => exact iff_of_true (safe _ _) (by simp [Even])
  | cons x xs ih =>
    have t := complete false x
    rw [cons,noAppend,t.2.2.1,List.map_cons,evenCons,←even,t.1]
    by_cases h : parity false x=false
    · rw [h,ih]
    exact iff_of_false (fun a => h a.1) (fun a => h a.1)

theorem moves (xs : List Word) (b : Word) (e : Even (xs.map weight)) :
    finalPhase (phase false) (interior xs b)=phase (parity false b) ∧
    output (phase false) (interior xs b)=interior (xs.map (expand false)) (expand false b) := by
  induction xs with
  | nil => exact ⟨(walk false b).1,(walk false b).2.2⟩
  | cons x xs ih =>
    rw [List.map_cons,evenCons] at e
    have g := (even x).mpr e.1
    have t := complete false x
    rw [cons,finalAppend,outputAppend,t.1,g,t.2.2.2 g,List.map_cons,cons]
    exact ⟨(ih e.2).1,congrArg _ (ih e.2).2⟩

def update (z : Int) := 5*z/2

theorem weights (xs : List Word) (e : Even (xs.map weight)) :
    (xs.map (expand false)).map weight=(xs.map weight).map update := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.map_cons,evenCons] at e
    simp only [List.map_cons,ih e.2,update,divided _ ((even x).mpr e.1)]

end Rule30.Rotor.Front.Pair.Compass.Bell.Crest.Scan.Climb
