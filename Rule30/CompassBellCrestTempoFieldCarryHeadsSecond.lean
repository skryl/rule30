import Rule30.CompassBellCrestTempoFieldCarryHeadsFirst

/-! The second pass writes the selector and operand side by side.
The selector is the parity of an unbounded prefix and is absent from
the input. A true selector becomes the new leading bit of its block. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Carry.Heads
open Pulse (Word)
open Phase (parity parityAppend)

def bias (a : Bool) : Nat := if a then 16 else 0
def phase (a : Bool) := bias a+8

def blocks : Bool → Word → Word
  | _,[] => []
  | a,b::w => block a b++blocks (a^^b) w

def generated (w : Word) := blocks false w++trailer (parity w)

theorem buildOne (a b : Bool) (v : Word) :
    Path (cfg (bias a) (piece b++v)) (piece b).length
      (cfg (bias (a^^b)) (v++block a b)) := by
  have h := pass (bias a) (piece b) v (by cases a <;> cases b <;> decide)
  rw [show batch (bias a) (piece b)=block a b by
    cases a <;> cases b <;> decide] at h
  cases a <;> cases b <;> exact h

theorem buildAll (a : Bool) (w v : Word) :
    Path (cfg (bias a) (w.flatMap piece++v)) (w.flatMap piece).length
      (cfg (bias (a^^parity w)) (v++blocks a w)) := by
  induction w generalizing a v with
  | nil => simp [blocks,parity,Path,go,iterateSource]
  | cons b w ih =>
    have r := ih (a^^b) (v++block a b)
    rw [← List.append_assoc] at r
    have s := (buildOne a b (w.flatMap piece++v)).then r
    simpa only [blocks,List.flatMap_cons,List.length_append,List.append_assoc,parity,
      Bool.xor_assoc] using s

theorem shifted (w : Word) : (w.flatMap piece).length%32=bias (parity w) := by
  induction w with
  | nil => rfl
  | cons b w ih =>
    rw [List.flatMap_cons,List.length_append,parity]
    cases p : parity w <;> rw [p] at ih <;> cases b <;>
      simp [bias,piece,z] at ih ⊢ <;> omega

theorem shiftBack (w : Word) :
    (bias (parity w)+40+(w.flatMap fill).length)%32=8%32 := by
  have q := shifted w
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
  rw [Bool.false_xor,List.append_assoc] at u
  have h := u.then (buildGuide _ _)
  rw [List.append_assoc] at h
  have y := blanks (bias (parity w)+40) (w.flatMap fill).length (generated w)
  rw [←quietTail,same (shiftBack w)] at y
  have l := (lengths w).2
  rw [stage,List.length_append,List.length_append,show guide.length=40 by rfl,
    ←Nat.add_assoc] at l
  rw [←l]
  exact h.then y

theorem written (w : Word) : Path (start w) (begin w) (cfg 8 (generated w)) :=
  (write w).then (writeHeads w)

theorem split (u v : Word) (a : Bool) :
    blocks a (u++v)=blocks a u++blocks (a^^parity u) v := by
  induction u generalizing a with
  | nil => simp [blocks,parity]
  | cons b u ih =>
    rw [List.cons_append,blocks,ih,blocks,List.append_assoc,parity,Bool.xor_assoc]

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Carry.Heads
