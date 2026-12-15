import Rule30.CompassBellCrestTempoFieldCarryChimeFirst

/-! The Tag.second generated tape consists of one pair per input
letter and a three-pair cycle indexed by the computed selector. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Carry.Chime
open Pulse (Word)
open Recur
open Recur.Tag (z data pad tail piece guide fill input stage first second begin block bias phase reg blocks)


open Recur.Tag (lengths quietTail shiftBack)

def generated (w : Word) := blocks false w++loop (reg false w)

theorem buildOne (a b : Bool) (v : Word) :
    Path (cfg (bias a) (piece b++v)) (piece b).length
      (cfg (bias (Recur.result a b)) (v++block a b)) := by
  have h := pass (bias a) (piece b) v (by cases a <;> cases b <;> decide)
  rw [show batch (bias a) (piece b)=block a b by
    cases a <;> cases b <;> decide] at h
  cases a <;> cases b <;> exact h

theorem buildAll (a : Bool) (w v : Word) :
    Path (cfg (bias a) (w.flatMap piece++v)) (w.flatMap piece).length
      (cfg (bias (reg a w)) (v++blocks a w)) := by
  induction w generalizing a v with
  | nil => simp [blocks,reg,Path,go,iterateSource]
  | cons b w ih =>
    have r := ih (Recur.result a b) (v++block a b)
    rw [← List.append_assoc] at r
    have s := (buildOne a b (w.flatMap piece++v)).then r
    simpa only [blocks,List.flatMap_cons,List.length_append,List.append_assoc,reg] using s

theorem buildGuide (a : Bool) (v : Word) :
    Path (cfg (bias a) (guide++v)) 40 (cfg (bias a+40) (v++loop a)) := by
  have h := pass (bias a) guide v (by cases a <;> decide)
  rw [show batch (bias a) guide=loop a by cases a <;> decide] at h
  exact h

theorem writeHeads (w : Word) : Path (cfg 0 (stage w)) (Tag.second w) (cfg 8 (generated w)) := by
  have u := buildAll false w (guide++w.flatMap fill)
  rw [List.append_assoc] at u
  have h := u.then (buildGuide _ _)
  rw [List.append_assoc] at h
  have y := blanks (bias (reg false w)+40) (w.flatMap fill).length (generated w)
  rw [←quietTail,same (shiftBack w)] at y
  have l := (lengths w).2
  rw [stage,List.length_append,List.length_append,show guide.length=40 by rfl,
    ←Nat.add_assoc] at l
  rw [←l]
  exact h.then y

theorem written (w : Word) : Path (start w) (begin w) (cfg 8 (generated w)) :=
  (write w).then (writeHeads w)


end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Carry.Chime
