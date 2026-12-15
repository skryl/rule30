import Rule30.CompassBellApertureSevenAskInput

/-!
The western rail depends only on the input records. The seed
bit controls one literal site on the other side of the origin.
-/
namespace Rule30.Watched.Control.Seven.Edge.Ask
open Harbor (Follows)

theorem tails (cs : List Bool) :
    Follows (load cs (Harbor.rail 0)) (286*cs.length) := by
  induction cs with
  | nil => intro j _;rw [show 286*(([] : List Bool).length)=0 by rfl,Nat.zero_add];rfl
  | cons c cs ih =>
    rw [load,List.length_cons,Nat.mul_succ];exact ih.shove _

def width (xs : List Bool) := 4+45*xs.length

theorem western (xs : List Bool) :
    Follows (Harbor.coast 4 (bus (blocks xs))) (286*width xs) := by
  have h := (tails ((blocks xs).flatMap word)).coast 4
  rw [duration,show 286*(45*xs.length)+286*4=286*width xs by unfold width;omega] at h
  exact h

def extent (xs : List Bool) := 286*width xs+4

def code : Encoding where
  left := Harbor.west
  right := ⟨[false],by decide⟩
  start w := -↑(extent w.tail)
  data w := (List.range (extent w.tail+7)).map
    (fun i => row (head w) w.tail (↑i-↑(extent w.tail)))

theorem encoded (w : List Bool) :
    code.row w=row (head w) w.tail := by
  let d := extent w.tail
  funext i
  rw [Encoding.row]
  by_cases l : i< -↑d
  · rw [if_pos (show i<code.start w from l)]
    change Harbor.west.read (-↑d-i-1).toNat=_
    rw [Harbor.western,row,initial,build,if_pos (by omega)]
    rw [show (-i).toNat=286*width w.tail+(5+(-↑d-i-1).toNat) by unfold d extent at *;omega]
    exact (western w.tail _ (by omega)).symm
  rw [if_neg (show ¬i<code.start w from l)]
  have m : (code.data w).length=d+7 := by simp [code,d]
  by_cases r : i≤6
  · rw [dif_pos (by rw [m];change (i- -↑d).toNat<_ ;omega),List.get_eq_getElem]
    simp only [code,List.getElem_map,List.getElem_range]
    rw [show (↑((i- -↑(extent w.tail)).toNat):Int)-↑(extent w.tail)=i by
      change (↑((i- -↑d).toNat):Int)-↑d=i;omega]
  rw [dif_neg (by rw [m];change ¬(i- -↑d).toNat<_ ;omega)]
  have z (k : Nat) : code.right.read k=false := by
    change (⟨[false],by decide⟩ : Period).read k=false
    simp [Period.read]
  rw [z,row,initial,build,if_neg (by omega)]
  have a : seed (head w)<2^6 := by cases head w <;> decide
  exact (Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le a
    (Nat.pow_le_pow_right (by decide) (by omega)))).symm

theorem one (xs : List Bool) :
    code.row (true::xs)=flip (code.row (false::xs)) 1 := by
  rw [encoded,encoded]
  change row true xs=flip (row false xs) 1
  funext i
  rw [row,row,initial,initial,flip]
  by_cases p : i=1
  · subst i;rfl
  rw [if_neg p,build,build]
  split
  · rfl
  have v : seed false=seed true ^^^ 2^0 := rfl
  rw [v,Nat.testBit_xor,Nat.testBit_two_pow]
  simp [show 0≠i.toNat-1 by omega]

theorem stationary (w : List Bool) (t : Nat) :
    detector.fires (run (code.row w) t) ↔ ∃ i,t=45*i+13 ∧ report (head w) w.tail i=true := by
  rw [encoded,alarms]

end Rule30.Watched.Control.Seven.Edge.Ask
