import Rule30.DoubleTapeCascadeInfinite

/-! Pull an infinite zero-extended operand backwards under any
specified upper input. Each group of eight ticks costs just one
additional period of the common left background. -/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape.Direction.Cascade
open Ruler

def anchor (r : Nat) : Int := 200+16*r
def seam (ds : List Digit) (r : Nat) := syncBase (anchor r) (ds.length+r)
def ground (upper : Row) (r : Nat) : Row :=
  fun i => if i<200 then profile (anchor r) i else upper i

def pull (upper : Row) (ds : List Digit) : Nat → Row
  | 0 => fun i => if i<200 then stream 200 ds i else upper i
  | r+1 =>
    aim (ground upper (r+1)) (pull (frame upper 8) ds r)
      200 8 (200-seam ds (r+1)).toNat

theorem seam.low (ds : List Digit) (r : Nat) : seam ds r< -4000 := by
  unfold seam syncBase anchor
  omega

theorem pull.upper (upper : Row) (ds : List Digit) (r : Nat) (i : Int) (hi : 200≤i) :
    pull upper ds r i=upper i := by
  cases r with
  | zero => exact if_neg (by omega)
  | succ r => rw [pull,aim.outside _ _ _ _ _ _ (by omega),ground,if_neg (by omega)]

theorem pull.lower (upper : Row) (ds : List Digit) (r : Nat) (i : Int) (lo : i<seam ds r) :
    pull upper ds r i=profile (anchor r) i := by
  have e := seam.low ds r
  cases r with
  | zero =>
    exact (show pull upper ds 0 i=stream 200 ds i from if_pos (by omega)).trans
      (stream.outside _ _ _ lo)
  | succ r =>
    rw [pull,aim.outside _ _ _ _ _ _ (by omega),ground,if_pos (by omega)]

theorem pull.step (u : Row) (ds : List Digit) (r : Nat) :
    frame (pull u ds (r+1)) 8=pull (frame u 8) ds r := by
  let b := seam ds (r+1)
  let j := anchor (r+1)
  have shiftBack : j-16=anchor r := by unfold j anchor;omega
  have high : 200≤anchor r := by unfold anchor;omega
  have edge := seam.low ds (r+1)
  have gap : b+288≤seam ds r := by unfold b seam syncBase anchor;omega
  have inside (i : Int) (lo : b≤i) (hi : i<200) :
      frame (pull u ds (r+1)) 8 i=pull (frame u 8) ds r i := by
    unfold b at lo
    rw [pull,aim.correct _ _ _ _ _ _ (by omega) hi]
  have synced : Agree (frame (pull u ds (r+1)) 8) (frame (profile j) 8) b 288 := by
    intro i lo hi
    have a : i<200 := by unfold b at hi;omega
    rw [inside i lo a,pull.lower _ _ r i (by omega),profile.advance _ _ (by omega),shiftBack]
  have forced : Agree (pull u ds (r+1)) (profile j) b 32 := synchronized synced
  have together (i : Int) (hi : i<b+32) : pull u ds (r+1) i=profile j i := by
    by_cases a : i<b
    · exact pull.lower _ _ _ _ a
    exact forced i (by omega) hi
  funext i
  by_cases h : 200≤i
  · rw [pull.upper _ _ _ _ h,Ruler.same (pull.upper u ds (r+1)) 8 i h]
  by_cases a : b≤i
  · exact inside i a (by omega)
  have eq : frame (pull u ds (r+1)) 8 i=frame (profile j) 8 i :=
    light_cone (fun k _ hi => together _ (by omega))
  rw [eq,profile.advance _ _ (by omega),shiftBack,pull.lower _ _ _ _ (by omega)]

theorem pull.done (u : Row) (ds : List Digit) (r : Nat) (i : Int) (lo : i<200) :
    frame (pull u ds r) (8*r) i=stream 200 ds i := by
  induction r generalizing u with
  | zero => rw [Nat.mul_zero,Ruler.origin];exact if_pos lo
  | succ r ih => rw [show 8*(r+1)=8+8*r by omega,add,pull.step,ih]

/-- The upper row returns after 202 ticks. Starting seven ticks before
that return puts the actual detector in phase with the last inverse. -/
def quiet (ds : List Digit) (n : Nat) :=
  frame (pull (frame base 195) ds (505*n+1)) 7

theorem base.edge : Rightmost base (stock 1928) 200 := by
  constructor
  · decide
  exact fun _ hi => if_neg (by omega)

theorem base.returns : Returns base 200 202 := by
  have top (j : Int) (hi : 201≤j) : base j=stock 1928 j := base.edge.2 _ (by omega)
  have r : Returns base 201 101 := by
    intro j hi
    rw [Ruler.same top _ _ hi,top _ hi,phase,stock,stock]
    exact bit.same (by omega)
  exact r.twice

theorem quiet.upper (ds : List Digit) (n : Nat) (j : Int) (hi : 200≤j) :
    quiet ds n j=base j := by
  rw [quiet,Ruler.same (pull.upper _ _ _) 7 j hi,←add]
  exact base.returns j hi

theorem quiet.done (ds : List Digit) (n : Nat) (i : Int) (hi : i<200) :
    frame (quiet ds n) (4040*n+1) i=stream 200 ds i := by
  rw [quiet,←add,show 7+(4040*n+1)=8*(505*n+1) by omega,pull.done _ _ _ _ hi]

theorem quiet.lower (ds : List Digit) (n : Nat) (i : Int)
    (hi : i+14<seam ds (505*n+1)) :
    quiet ds n i=frame (profile (anchor (505*n+1))) 7 i :=
  light_cone (fun j _ bound => pull.lower _ _ _ _ (by omega))

end Rule30.Rotor.Front.Pair.Compass.DoubleTape.Direction.Cascade
