import Rule30.DoubleTapeUpdate

/-! Two independent incoming magnitudes, each with its own zero
gate. The lower one has a second, binary representation on the
carry rays of a time-shifted infinite stream. -/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape
open Ruler

variable {x y z : Row} {o : Int} {a b w n c : Nat} {r : Nat → Int}

/-- Place the next command below even the deepest selected tap. -/
def lower (w n : Nat) := leftCell w-1818*↑(2^n:Nat)-1684

def delay (n c : Nat) := 2^n-c

private def combine (z y : Row) (o : Int) (m : Nat) : Row := fun j =>
  if j<o then frame z (2020*m) j else y j

/-- A is a single marker on the low stock. Just above it are a
saved bit and a second command. The middle is a shifted copy of
the stream. The high end supplies an independent B. -/
def stack (z y : Row) (o : Int) (w a n c : Nat) (s : Bool) : Row := fun j =>
  let d := lower w n
  if j<d-5 then clear (stock 0) (leftCell a) j
  else if j<d then
    if j=d-5 then s else decide (j=d-4 ∨ j=d-1)
  else combine z y o (delay n c) j

private theorem streamEdge (q : Rightmost (shift z o) (stock 820) (-1))
    (m : Nat) : Rightmost (shift (frame z (2020*m)) o) (stock 820) (-1) := by
  have v := Ruler.front q (2020*m)
  have e : stock (820+2020*m)=stock 820 := by
    funext j
    unfold stock
    exact bit.same (by omega)
  rwa [move,phase,e] at v

private theorem paired (h : Incoming y o b) (q : Rightmost (shift z o) (stock 820) (-1))
    (m : Nat) : Incoming (combine z y o m) o b := by
  apply h.copy
  intro j hj
  by_cases hi : j<o
  · rw [combine,if_pos hi,show j=o-1 by omega,h.command]
    have v := (streamEdge q m).1
    rw [shift,show (-1:Int)+o=o-1 by omega,show stock 820 (-1)=false by decide] at v
    simpa using v
  exact if_neg hi

private theorem alignLower (w n : Nat) (j : Int) :
    stock 0 (j+lower w n)=stock 820 j := by
  unfold stock
  apply bit.same
  unfold lower leftCell
  omega

private theorem position (w n c : Nat) (le : c≤2^n) :
    lower w n+1684+1818*c+↑(2020*delay n c:Nat)=leftCell (w+delay n c) := by
  unfold lower leftCell delay
  omega

/-- A shifted growing marker viewed from the lower command is
itself an incoming magnitude. Only its prefix through the marker
is needed for this interpretation. -/
private theorem descending (h : Bank z w) (le : c≤2^n)
    (cmd : x (lower w n-1)=true)
    (e : ∀ j, lower w n≤j → j≤lower w n+1684+1818*c+1 →
        x j=frame z (2020*delay n c) j) :
    Incoming x (lower w n) c := by
  let v : Row := fun j => if j<0 then stock 820 j else x (j+lower w n)
  have u := h.grow (delay n c)
  have d := position w n c le
  refine ⟨v,⟨?_,?_⟩,?_,⟨?_,⟨0,by decide,fun i hi => False.elim (Nat.not_lt_zero i hi)⟩⟩,?_⟩
  · rw [shift,show (-1:Int)+lower w n=lower w n-1 by omega,cmd]
    change true≠stock 820 (-1)
    decide
  · intro j hj
    exact (if_neg (by omega : ¬j<0)).symm
  · unfold Aligned
    rw [show Form.right.phase=90 by rfl]
    omega
  · intro i hi
    change i<5 at hi
    unfold v
    rw [if_neg (by omega),e _ (by omega) (by omega),frame,
      show 1681+1818*(c:Int)+i+lower w n+↑(2020*delay n c:Nat)=
        197+202*↑(w+delay n c:Nat)+i by unfold leftCell at d;omega]
    exact u.2.1.1 i hi
  intro j hj
  unfold v
  rw [Bool.false_and,Bool.xor_false]
  split
  · rfl
  rw [e _ (by omega) (by omega),frame,u.gap.1 _ (by omega),←alignLower w n]
  unfold stock
  exact bit.same (by omega)

theorem stacked (h : Bank z w) (q : Rightmost (shift z o) (stock 820) (-1))
    (yHigh : Incoming y o b) (hi : leftCell w+1<o)
    (gap : leftCell a+6<lower w n) (le : c≤2^n) (s : Bool) :
    let x := stack z y o w a n c s
    Registers x o a b ∧ Registers x (lower w n) a c ∧
    Store x (lower w n) false s := by
  have lo : lower w n+1684+1818*c+1<o := by unfold lower;omega
  have low : Bank (stack z y o w a n c s) a := by
    apply (Bank.install (x:=stock 0) (a:=a) (fun _ _ => rfl)).copy
    intro j hj
    exact if_pos (by omega)
  have edge : Incoming (stack z y o w a n c s) o b := by
    apply (paired yHigh q (delay n c)).copy
    intro j hj
    simp only [stack,if_neg (by omega : ¬j<lower w n-5),if_neg (by omega : ¬j<lower w n)]
  have down : Incoming (stack z y o w a n c s) (lower w n) c := by
    apply descending h le
    · simp [stack,show lower w n-1<lower w n by omega]
    intro j l r
    simp only [stack,if_neg (by omega : ¬j<lower w n-5),if_neg (by omega : ¬j<lower w n),
      combine,if_pos (by omega : j<o)]
  refine ⟨⟨low,edge,by unfold leftCell at *;omega⟩,
    ⟨low,down,by unfold leftCell at *;omega⟩,?_⟩
  simp [Store,stack,show lower w n-5<lower w n by omega,
    show lower w n-4<lower w n by omega,show lower w n-3<lower w n by omega,
    show lower w n-2<lower w n by omega]


private theorem middle (q : Rightmost (shift z o) (stock 820) (-1))
    (yHigh : Incoming y o b) (s : Bool) (i : Nat) (le : i≤b)
    (j : Int) (lo : lower w n≤j) (hi : j<o) :
    frame (stack z y o w a n c s) (2020*i) j=
      frame z (2020*(delay n c+i)) j := by
  have above (j : Int) (l : lower w n≤j) :
      stack z y o w a n c s j=combine z y o (delay n c) j := by
    simp only [stack,if_neg (by omega : ¬j<lower w n-5),if_neg (by omega : ¬j<lower w n)]
  have below (j : Int) (l : j<o) :
      combine z y o (delay n c) j=frame z (2020*delay n c) j := if_pos l
  rw [Ruler.same above _ j lo,Nat.mul_add,add]
  exact (paired yHigh q _).sameLower (streamEdge q _) below _ (by omega) _ hi

/-- The reference clock is initialized to 2^n−C. Upper and lower
inputs are independent. Through either zero, the selected taps
decode to the negative of the remaining C modulo 2^n. -/
theorem difference (q : Rightmost (shift z o) (stock 820) (-1))
    (yHigh : Incoming y o b) (v : Transit.Front.Rays z 2020 r)
    (bounds : ∀ k : Nat, leftCell w-1818*↑(2^k:Nat)≤r k ∧ r k<o)
    (a : Nat) (s : Bool) (le : c≤2^n) (i : Nat) (hi : i≤b) (lo : i≤c) :
    let x := stack z y o w a n c s
    Transit.Front.find z 2020 r 0 0 (digits x r i) n = (2^n-(c-i))%2^n := by
  dsimp only
  rw [show 2^n-(c-i)=delay n c+i by unfold delay;omega]
  apply decoded v
  intro k hk
  have p := Nat.pow_le_pow_right (by decide : 0<2) (Nat.le_of_lt hk)
  obtain ⟨l,d⟩ := bounds k
  have guard : lower w n≤r k := by
    unfold lower
    have e := Int.ofNat_le.mpr p
    omega
  exact (middle q yHigh s i hi _ guard d).symm

end Rule30.Rotor.Front.Pair.Compass.DoubleTape
