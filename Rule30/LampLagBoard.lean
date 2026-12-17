import Rule30.LampLoopResult

/-!
Parallel verification of a two-round delay. A bit position in each
natural number represents one complete input. All assignments to sites
three through twenty-one fit into 2^19 lanes. The two lower sites are
the high register copies. No values beyond this cone are assumed.
-/
namespace Rule30.Quick.LampLag

set_option Elab.async false
set_option maxHeartbeats 3000000
set_option maxRecDepth 12000

abbrev Board := Nat → Nat
abbrev lanes : Nat := 2^19
def all : Nat := 2^lanes-1

/-- The i-th binary digit of 0 through 2^d−1, in increasing order. -/
def col (i : Nat) : Nat → Nat
| 0 => 0
| d+1 =>
    if i=d then (2^(2^d)-1) <<< (2^d)
    else let y := col i d; y ||| (y <<< (2^d))

private theorem blank (i d : Nat) (l : d≤i) : col i d=0 := by
  induction d with
  | zero => rfl
  | succ d ih =>
    rw [col,if_neg (by omega)]
    simp [ih (by omega)]

theorem digit (i d j : Nat) :
    (col i d).testBit j=(decide (j<2^d) && j.testBit i) := by
  induction d generalizing j with
  | zero =>
    cases j with
    | zero => simp [col]
    | succ j => simp [col]
  | succ d ih =>
    by_cases k : d+1≤i
    · rw [blank i _ k,Nat.zero_testBit]
      by_cases b : j<2^(d+1)
      · rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le b (Nat.pow_le_pow_right (by decide) k)),
          Bool.and_false]
      rw [decide_eq_false b,Bool.false_and]
    rw [col,Nat.pow_succ]
    by_cases a : j<2^d
    · rw [decide_eq_true (by omega),Bool.true_and]
      split
      · next e =>
        rw [Nat.testBit_shiftLeft,decide_eq_false (by omega),Bool.false_and,e,
          Nat.testBit_lt_two_pow a]
      rw [Nat.testBit_or,Nat.testBit_shiftLeft,decide_eq_false (by omega)]
      simp only [ih,decide_eq_true a,Bool.true_and,Bool.false_and,Bool.or_false]
    obtain ⟨b,e⟩ : ∃ b, j=2^d+b := ⟨j-2^d,by omega⟩
    subst j
    have f : decide (2^d+b<2^d*2)=decide (b<2^d) := by
      apply decide_eq_decide.mpr; omega
    rw [f]
    split
    · next g =>
      rw [Nat.testBit_shiftLeft,decide_eq_true (by omega),Bool.true_and,
        Nat.add_sub_cancel_left,Nat.testBit_two_pow_sub_one,g,Nat.testBit_two_pow_add_eq]
      by_cases v : b<2^d
      · rw [decide_eq_true v,Nat.testBit_lt_two_pow v]; rfl
      rw [decide_eq_false v,Bool.false_and]
    next g =>
      rw [Nat.testBit_or,Nat.testBit_shiftLeft,decide_eq_true (by omega),Bool.true_and,
        Nat.add_sub_cancel_left,ih,ih,decide_eq_false a,Bool.false_and,Bool.false_or,
        Nat.testBit_two_pow_add_gt (by omega)]

def inputs : Board
| 0 => all
| 1 => all
| i+2 => col i 19

def give (b : Bool) := if b then all else 0
def tick (c : Bool) (x : Board) : Board
| 0 => give c ^^^ (x 0 ||| x 1)
| i+1 => x i ^^^ (x (i+1) ||| x (i+2))

def moves (x : Board) : Nat → Board
| 0 => x
| t+1 => tick (clock t) (moves x t)

def inv (a : Nat) := a ^^^ all
def change (x : Board) (i : Nat) : Board := fun j => if j=i then inv (x j) else x j
def both (x : Board) := x 0 &&& x 1
def low (x : Board) := x 0 &&& (inv (x 2) &&& inv (x 3) &&& x 4)

def Fits (X : Board) (x j k : Nat) := ∀ i, i<k → (X i).testBit j=x.testBit i
def high (x : Nat) := x.testBit 0 && x.testBit 1

variable {X : Board} {x j k : Nat}

theorem lane (h : j<lanes) : all.testBit j=true := by
  rw [all,Nat.testBit_two_pow_sub_one,decide_eq_true h]

theorem invert (h : j<lanes) (a : Nat) : (inv a).testBit j=(!a.testBit j) := by
  rw [inv,Nat.testBit_xor,lane h,Bool.xor_true]

theorem fit (a : Pace.Active x) : Fits inputs x (x / 2^2 % lanes) 21 := by
  have h := Nat.mod_lt (x / 2^2) (show 0<lanes by decide)
  intro i l
  match i with
  | 0 => exact (lane h).trans (Eq.symm a.2)
  | 1 => exact (lane h).trans (a.1.1.trans a.2).symm
  | i+2 =>
    rw [inputs,digit,decide_eq_true h,Bool.true_and,Nat.testBit_mod_two_pow,
      decide_eq_true (by omega),Bool.true_and,Nat.testBit_div_two_pow]

theorem Fits.moves {t : Nat} (p : Fits X x j (k+t)) (h : j<lanes) :
    Fits (LampLag.moves X t) (sweep x t) j k := by
  induction t generalizing k with
  | zero => exact p
  | succ t ih =>
    have q := ih (k:=k+1) (by rw [show k+1+t=k+(t+1) by omega];exact p)
    rw [LampLag.moves,sweep]
    intro i l
    cases i with
    | zero =>
      have f : (give (clock t)).testBit j=clock t := by
        cases clock t
        · exact Nat.zero_testBit _
        exact lane h
      rw [tick,Nat.testBit_xor,Nat.testBit_or,q 0 (by omega),q 1 (by omega),
        f,Watched.tick_zero]; rfl
    | succ i =>
      rw [tick,Nat.testBit_xor,Nat.testBit_or,q i (by omega),q _ (by omega),
        q _ (by omega),Watched.tick_next]; rfl

theorem Fits.change (p : Fits X x j k) (h : j<lanes) (i : Nat) :
    Fits (LampLag.change X i) (x ^^^ 2^i) j k := by
  intro m l
  rw [LampLag.change,Nat.testBit_xor,Nat.testBit_two_pow]
  split
  · next e => rw [invert h,p m l,decide_eq_true e.symm,Bool.xor_true]
  next e => rw [p m l,decide_eq_false (Ne.symm e),Bool.xor_false]

theorem Fits.low (p : Fits X x j k) (h : j<lanes) (l : 5≤k) :
    (LampLag.low X).testBit j=mark x := by
  simp only [LampLag.low,Nat.testBit_and,invert h,p 0 (by omega),
    p 2 (by omega),p 3 (by omega),p 4 (by omega)]
  rfl

theorem Fits.both (p : Fits X x j k) (l : 2≤k) :
    (LampLag.both X).testBit j=high x := by
  rw [LampLag.both,Nat.testBit_and,p 0 (by omega),p 1 (by omega),high]

end Rule30.Quick.LampLag
