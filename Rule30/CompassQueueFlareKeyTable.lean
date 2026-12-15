import Rule30.CompassQueueFlareRim

/-! A 17-cell prefix at the first departure from the periodic wall.
The two opening words are followed by the sampled bit. Every possible
predecessor has one of eleven other prefixes further to the left.
Nothing above the prefix enters the backward invariant. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Key
open Center (word_bit)
open Center.Reverse (word short invert invert_ok)
open Rim (model Boundary)

abbrev Index := Fin 13

def phase (j : Index) : Int :=
  if j.val<4 then 37 else if j.val<6 then 44 else if j.val<7 then 81 else
  if j.val<10 then 89 else 130

def label (j : Index) : Nat :=
  [721,9937,47825,67281,16302,57262,31826,40194,77058,105730,
   5345,31073,47457][j.val]?.getD 0

def distance (j : Index) : Nat :=
  [11,11,11,11,18,18,5,6,6,6,10,2,2][j.val]?.getD 0

def prior (j : Index) (e : Fin 4) : Index :=
  let i := match j.val with
  | 0 => 11
  | 1 => 12
  | 2 => 11
  | 3 => if e.val=2 then 11 else 12
  | 4 | 5 => 10
  | 6 => if e.val=0 then 2 else 3
  | 7 => 5
  | 8 => 4
  | 9 => if e.val%2=0 then 5 else 4
  | 10 => 6
  | 11 => if e.val=0 then 7 else 8
  | _ => if e.val=0 then 9 else 7
  ⟨i%13,by omega⟩

def Profile (x : Row) (a : Int) (j : Index) :=
  Base x a (phase j) ∧ word x a 17=label j

theorem departure : ∀ j : Index,
    (label j).testBit 0≠bit (phase j) ∧
    (2≤j.val → label j≠721 ∧ label j≠9937) ∧
    0<distance j ∧ distance j≤32 := by decide +kernel

set_option maxHeartbeats 5000000 in
theorem checked : ∀ j : Index, ∀ e : Fin 4,
    let k := prior j e
    let d := distance j
    2≤k.val ∧ phase k%143=(phase j-39-↑d)%143 ∧ label k<2^17 ∧
    invert (word (model (phase j) (label j)) (-31) 48) e.val 48%2^(32-d+17)=
      word (model (phase k) (label k)) (↑d-32) (32-d+17) := by decide +kernel

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Key
