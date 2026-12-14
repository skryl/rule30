import Rule30.WatchHeadCarry

/-!
Two amounts as counts of occupied positions. A position has two
one-bit records. The order of the two banks alternates by position.
Every transition changes just one bit in the whole array.

The parameter `mode` will be fixed by two calibration readings per
position from one physical Rule 30 source. Both paths from 00 to 10
and back work at every position. The two holds allow a carry to
change only a higher pair.
-/
namespace Rule30.HeadWalk

abbrev Layout := Nat → Bool

def owner (i : Nat) := decide (i%2=1)

def path (mode : Bool) (d : Nat) (right : Bool) : Bool :=
  match d%8 with
  | 1 => right == mode
  | 3 | 4 => !right
  | 5 => !mode
  | 6 => right
  | _ => false

def cell (m : Layout) (i n : Nat) (b : Bool) :=
  path (m i) n (b ^^ owner i)

def level (n k : Nat) := n / 2^(2*k)

def bit (m : Layout) (i n k : Nat) (b : Bool) :=
  cell m (i+k) (level n k) b

def total (m : Layout) (i n : Nat) (b : Bool) : Nat :=
  if n=0 then 0 else
    (cell m i n b).toNat + total m (i+1) (n/4) b
termination_by n
decreasing_by exact Nat.div_lt_self (by omega) (by decide)

def record (m : Layout) (n k : Nat) := bit m 0 n k
def amount (m : Layout) (n : Nat) := total m 0 n

variable {m : Layout} {i n k q : Nat} {b : Bool}

theorem level_zero (n : Nat) : level n 0=n := by simp [level]

theorem weights (k : Nat) : 2^(2*(k+1))=4*2^(2*k) := by
  rw [Nat.mul_succ,Nat.pow_add,Nat.mul_comm]

theorem level_next (n k : Nat) : level n (k+1)=level (n/4) k := by
  rw [level,level,weights,Nat.div_div_eq_div_mul]

theorem bit_zero (m : Layout) (i n : Nat) (b : Bool) :
    bit m i n 0 b=cell m i n b := by rw [bit,level_zero,Nat.add_zero]

theorem bit_next (m : Layout) (i n k : Nat) (b : Bool) :
    bit m i n (k+1) b=bit m (i+1) (n/4) k b := by
  rw [bit,bit,level_next,show i+(k+1)=i+1+k by omega]

theorem sum (m : Layout) (i n : Nat) (b : Bool) :
    total m i n b=(cell m i n b).toNat+total m (i+1) (n/4) b := by
  by_cases e : n=0
  · rw [e,total,if_pos rfl,show 0/4=0 by decide,total,if_pos rfl]
    rfl
  rw [total,if_neg e]

theorem hold (m : Layout) (i : Nat) (h : n%4=3) (b : Bool) :
    cell m i (n+1) b=cell m i n b := by
  unfold cell path
  rcases (show n%8=3 ∨ n%8=7 by omega) with e|e
  · rw [e,show (n+1)%8=4 by omega]
  rw [e,show (n+1)%8=0 by omega]

/-- The phase exposes consecutive values of the addressed digit. -/
theorem digits (e : n+1=2^(2*k)*(q+1)) :
    level n k=q ∧ level (n+1) k=q+1 := by
  induction k generalizing n with
  | zero =>
    simp only [level_zero]
    simp at e
    omega
  | succ k ih =>
    rw [weights,Nat.mul_assoc] at e
    rw [level_next,level_next,show (n+1)/4=n/4+1 by omega]
    exact ih (by omega)

/-- All cells except the addressed pair survive. Each amount changes
by precisely the change in its own bit there. -/
theorem preserve (m : Layout) (i : Nat) (e : n+1=2^(2*k)*(q+1))
    (a : q%4<3) (b : Bool) :
    (∀ j,j≠k → bit m i (n+1) j b=bit m i n j b) ∧
    total m i (n+1) b + (bit m i n k b).toNat =
      total m i n b + (bit m i (n+1) k b).toNat := by
  induction k generalizing i n with
  | zero =>
    simp at e
    have d : (n+1)/4=n/4 := by omega
    constructor
    · intro j h
      cases j with
      | zero => contradiction
      | succ j => rw [bit_next,bit_next,d]
    rw [sum,sum m i n,bit_zero,bit_zero,d]
    omega
  | succ k ih =>
    rw [weights,Nat.mul_assoc] at e
    obtain ⟨p,t⟩ := ih (i+1) (n:=n/4) (by omega)
    have d : (n+1)/4=n/4+1 := by omega
    have f := hold m i (n:=n) (by omega) b
    constructor
    · intro j h
      cases j with
      | zero => rw [bit_zero,bit_zero,f]
      | succ j => rw [bit_next,bit_next,d,p j (by omega)]
    rw [sum,sum m i n,bit_next,bit_next,d,f]
    omega

end Rule30.HeadWalk
