import Rule30.ForwardLoomWeavePin

/-! Literal installation of the finite cold field. The upper half
of the row, starting at the single input ray, is kept verbatim. -/
namespace Rule30.ForwardLoom.Weave
open HiddenTile
open Ruler (frame)

def lower : List Block → Nat → Nat → Bool
  | [], _, _ => false
  | b::bs, p, i =>
      if i<span b then (field b p).testBit (span b-1-i)
      else lower bs (p+skew b) (i-span b)

def place (x : Row) (j : Int) (bs : List Block) : Row :=
  fun i => if i<j then lower bs 17 (j-1-i).toNat
    else if i<j+957 then pad.testBit (i-j).toNat else x i

theorem cold_of_lower {x : Row} {j : Int} {bs : List Block} {p : Nat}
    (h : ∀ i<j, x i=lower bs p (j-1-i).toNat) : Cold x j p bs := by
  induction bs generalizing j p with
  | nil => trivial
  | cons b bs ih =>
    rw [Cold]
    constructor
    · intro i hi
      rw [h _ (by omega),lower,if_pos (by omega)]
      congr 1
      omega
    apply ih
    intro i hi
    rw [h _ (by omega),lower,if_neg (by omega)]
    congr 1
    omega

theorem loaded (x : Row) (j : Int) (bs : List Block) : Loaded (place x j bs) j bs := by
  constructor
  · exact cold_of_lower fun i hi => by rw [place,if_pos hi]
  intro i hi
  rw [place,if_neg (by omega),if_pos (by omega)]
  congr 1
  omega

theorem upper (x : Row) (j : Int) (bs : List Block) {i : Int} (h : j+957≤i) :
    place x j bs i=x i := by
  rw [place,if_neg (by omega),if_neg (by omega)]

theorem separate (x y : Row) (j : Int) (bs : List Block) {i : Int} (h : i<j+957) :
    place x j bs i=place y j bs i := by
  simp only [place,if_pos h]

theorem lower_zero (bs : List Block) (p i : Nat) (h : width bs≤i) :
    lower bs p i=false := by
  induction bs generalizing p i with
  | nil => rfl
  | cons b bs ih =>
    rw [width] at h
    rw [lower,if_neg (by omega)]
    exact ih _ _ (by omega)

theorem blank (x : Row) (j : Int) (bs : List Block) {i : Int} (h : i<j-↑(width bs)) :
    place x j bs i=false := by
  rw [place,if_pos (by omega)]
  exact lower_zero _ _ _ (by omega)

end Rule30.ForwardLoom.Weave
