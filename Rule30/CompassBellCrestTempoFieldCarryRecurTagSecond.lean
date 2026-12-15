import Rule30.CompassBellCrestTempoFieldCarryRecurTagFirst

/-! The generated first head is the state obtained after complementing
once for each preceding zero. The second head is the current operand. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Carry.Recur.Tag
open Pulse (Word)


def bias (a : Bool) : Nat := if a then 16 else 0
def phase (a : Bool) := bias a+8

def reg : Bool → Word → Bool
  | a,[] => a
  | a,b::w => reg (result a b) w

def blocks : Bool → Word → Word
  | _,[] => []
  | a,b::w => block a b++blocks (result a b) w

def generated (w : Word) := blocks false w++trailer (reg false w)

theorem buildOne (a b : Bool) (v : Word) :
    Path (cfg (bias a) (piece b++v)) (piece b).length
      (cfg (bias (result a b)) (v++block a b)) := by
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
    have r := ih (result a b) (v++block a b)
    rw [← List.append_assoc] at r
    have s := (buildOne a b (w.flatMap piece++v)).then r
    simpa only [blocks,List.flatMap_cons,List.length_append,List.append_assoc,reg] using s

theorem shifted (a : Bool) (w : Word) :
    (bias a+(w.flatMap piece).length)%32=bias (reg a w) := by
  induction w generalizing a with
  | nil => cases a <;> rfl
  | cons b w ih =>
    rw [List.flatMap_cons,List.length_append,reg,←ih (result a b)]
    cases a <;> cases b <;> simp [bias,result,piece,z] <;> omega

theorem shiftBack (w : Word) :
    (bias (reg false w)+40+(w.flatMap fill).length)%32=8%32 := by
  have q := shifted false w
  rw [show bias false=0 by rfl,Nat.zero_add] at q
  have h := (lengths w).2
  rw [stage,List.length_append,List.length_append,show guide.length=40 by rfl,second] at h
  omega

theorem buildGuide (a : Bool) (v : Word) :
    Path (cfg (bias a) (guide++v)) 40 (cfg (bias a+40) (v++trailer a)) := by
  have h := pass (bias a) guide v (by cases a <;> decide)
  rw [show batch (bias a) guide=trailer a by cases a <;> decide] at h
  exact h

theorem writeHeads (w : Word) : Path (cfg 0 (stage w)) (second w) (cfg 8 (generated w)) := by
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


end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Carry.Recur.Tag
