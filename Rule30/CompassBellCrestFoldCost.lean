import Rule30.CompassBellCrestFoldSimulation

namespace Rule30.Rotor.Front.Pair.Compass.Bell.Crest.Scan.Fold

theorem widthEq (xs : Data) : width xs=2*mass xs+2*xs.length := by
  induction xs with
  | nil => rfl
  | cons p xs ih => rw [width,mass,units,List.length_cons,ih];omega

theorem shrink (xs : Data) : 2*mass (down xs)≤mass xs := by
  induction xs with
  | nil => exact Nat.le_refl _
  | cons p xs ih =>
    change 2*mass (half p::down xs)≤_
    rw [mass,mass,front,front,half]
    dsimp only;omega

theorem cost (h : Nat) (xs : Data) (n : Nat) :
    (plan h xs n).length+2*n≤4*mass xs+2*(h*xs.length)+2*(2^h*n) := by
  induction h generalizing xs n with
  | zero => simp [plan]
  | succ h ih =>
    have p := shrink xs
    have z := ih (down xs) (2*n)
    rw [show (down xs).length=xs.length by rw [down,List.length_map],
      ←Nat.mul_assoc (2^h) 2 n,show 2^h*2=2^(h+1) from (Nat.pow_succ 2 h).symm] at z
    rw [plan,List.length_append,List.length_append,wireSize,widthEq,
      wait,List.length_replicate,Nat.succ_mul h]
    omega

theorem bits (xs : Data) : 2^rounds xs≤2*mass xs+2 := by
  rw [rounds,Nat.pow_succ]
  by_cases g : mass xs=0
  · rw [g,Nat.log2_zero];decide
  have z := Nat.log2_self_le g;omega

theorem linearLog (xs : Data) :
    (script xs).length≤8*mass xs+2*(rounds xs*xs.length)+2 := by
  have z := cost (rounds xs) xs 1
  rw [Nat.mul_one (2^rounds xs)] at z
  have := bits xs
  unfold script;omega

theorem seedSize (xs : Data) : (seed xs).length=8*(mass xs+xs.length+1) := by
  rw [seed,paperSize,span,widthEq,show [true].length=1 from rfl];omega

end Rule30.Rotor.Front.Pair.Compass.Bell.Crest.Scan.Fold
