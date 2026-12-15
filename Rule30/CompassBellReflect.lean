import Rule30.CompassBellApertureHalve

/-!
Arbitrary strings of U = 100 and D = 010 can precede an end
triple E = 001. A step of the rank calculation treats U as a
decrement and D as the reflection z ↦ -1-z. The phase is determined
by the parity of the current signed rank. One generation acts on
that rank by Euclidean division by two.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Bell.Aperture.Digits.Reflect

def atom (b : Bool) := if b then unit else gap
def body (xs : Bits) := xs.flatMap atom
def put (z : Int) (b : Bool) := if b then z-1 else -1-z
def rank (xs : Bits) := xs.foldl put (-1)
def phase (z : Int) : Fin 6 := if z%2=0 then 3 else 0
def emit (z : Int) (b : Bool) : Bits :=
  if b then (if z%2=0 then [true] else []) else [false]

def retain (z : Int) : Bits → Bits
  | [] => []
  | b::xs => emit z b ++ retain (put z b) xs

def down := retain (-1)
def tagged (xs : Bits) := body xs++stop
def beginAt (xs : Bits) := start (tagged xs)

theorem tile (z : Int) (b : Bool) :
    Reads (phase z) (atom b) (phase (put z b)) (body (emit z b)) := by
  have t : phase (z-1)=(if z%2=0 then 0 else 3) := by
    unfold phase
    by_cases h : z%2=0
    · rw [if_pos h,if_neg (by omega)]
    rw [if_neg h,if_pos (by omega)]
  have f : phase (-1-z)=phase (z-1) := by
    unfold phase
    by_cases h : (z-1)%2=0
    · rw [if_pos h,if_pos (by omega)]
    rw [if_neg h,if_neg (by omega)]

  cases b with
  | false =>
    rw [show put z false= -1-z from rfl,f,t]
    by_cases h : z%2=0
    · rw [if_pos h,show phase z=3 by simp [phase,h]]
      exact sepRight
    rw [if_neg h,show phase z=0 by simp [phase,h]]
    exact sepLeft
  | true =>
    rw [show put z true=z-1 from rfl,t]
    by_cases h : z%2=0
    · simp only [phase,h,emit,if_true]
      exact other true
    simp only [phase,h,emit,if_false,if_true]
    exact first true

theorem halve (z : Int) (b : Bool) : (emit z b).foldl put (z/2) = put z b/2 := by
  cases b <;> by_cases h : z%2=0 <;> simp [emit,h,put] <;> omega

theorem shift (xs : Bits) (z : Int) :
    (retain z xs).foldl put (z/2) = xs.foldl put z/2 := by
  induction xs generalizing z with
  | nil => rfl
  | cons b xs ih => rw [retain,List.foldl_append,halve,List.foldl_cons,ih]

theorem division (xs : Bits) : rank (down xs)=rank xs/2 := by
  simpa only [rank,down,show (-1:Int)/2= -1 from rfl] using shift xs (-1)

theorem passage (xs : Bits) (z : Int) :
    Reads (phase z) (body xs) (phase (xs.foldl put z)) (body (retain z xs)) := by
  induction xs generalizing z with
  | nil => exact empty _
  | cons b xs ih =>
    simpa only [body,List.flatMap_cons,List.foldl_cons,retain,List.flatMap_append]
      using (tile z b).join (ih (put z b))

end Rule30.Rotor.Front.Pair.Compass.Bell.Aperture.Digits.Reflect
