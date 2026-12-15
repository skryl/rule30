import Rule30.CompassBellCrestFoldPhysical

/-!
The parser counts positive and negative four-bit tokens before
each sentinel. Their two counts specify the length to skip over
the mirrored half. No execution pass is used to find a boundary.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Bell.Crest.Scan.Fold
open Pulse (Word)

def read : Nat → Word → Option (Nat×Nat)
  | 0,_ => none
  | k+1,w =>
    if w.take 4=U then (read k (w.drop 4)).map fun p => (p.1+1,p.2)
    else if w.take 4=D then (read k (w.drop 4)).map fun p => (p.1,p.2+1)
    else if w.take 8=S then some (0,0)
    else none

def decode : Nat → Word → Data
  | 0,_ => []
  | k+1,w =>
    match read w.length w with
    | none => []
    | some p => p::decode k (w.drop (4*units p))

def parse (w : Word) := decode w.length w

theorem scan (u w : Word) (k : Nat) (l : u.length<k) :
    read k (mirror u++w)=some (u.count true,u.count false) := by
  induction u generalizing w k with
  | nil =>
    cases k with
    | zero => omega
    | succ k => rfl
  | cons b u ih =>
    cases k with
    | zero => omega
    | succ k =>
      rw [List.length_cons] at l
      rw [mirror,List.append_assoc,List.append_assoc]
      have z := ih (symbol (!b)++w) k (by omega)
      cases b
      · change (read k (mirror u++(symbol (!false)++w))).map
          (fun p => (p.1,p.2+1))=_
        rw [z];simp [List.count_cons]
      change (read k (mirror u++(symbol (!true)++w))).map
          (fun p => (p.1+1,p.2))=_
      rw [z];simp [List.count_cons]

theorem firstPair (p : Nat×Nat) (w : Word) :
    read (part p++w).length (part p++w)=some p := by
  have l : (Rise.pair p.1 p.2).length<(part p++w).length := by
    rw [Rise.sizePair,List.length_append,partSize,units,front];omega
  have z := scan _ w _ l
  simp [Rise.pair,List.count_replicate] at z
  rw [List.length_append];exact z

theorem roomSeed (xs : Data) : xs.length≤(seed xs).length := by
  have z : xs.length≤width xs := by
    induction xs with
    | nil => exact Nat.le_refl _
    | cons p xs ih => rw [width,units,List.length_cons];omega
  rw [seed,paperSize,span];omega

theorem decoded (xs : Data) (k : Nat) (l : xs.length≤k) : decode k (seed xs)=xs := by
  induction xs generalizing k with
  | nil => cases k <;> rfl
  | cons p xs ih =>
    rw [List.length_cons] at l
    cases k with
    | zero => omega
    | succ k =>
      have q : seed (p::xs)=part p++seed xs := by
        rw [seed,paper,frame,List.flatMap_cons,List.append_assoc];rfl
      rw [q,decode,firstPair]
      dsimp only
      rw [←partSize,List.drop_left,ih _ (by omega)]

theorem parsed (xs : Data) : parse (seed xs)=xs := decoded _ _ (roomSeed _)

end Rule30.Rotor.Front.Pair.Compass.Bell.Crest.Scan.Fold
