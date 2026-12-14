import Rule30.StripBits

/-!
Relate the bit-parallel operations to a spacetime strip on the infinite
line. The first site of the strip uses bit coordinate h mod 13. A tick
reduces h by one, so each new site uses the coordinate of its old left
neighbor. The two exterior sites are unrestricted at the next tick.
-/
namespace Rule30.StripBits

def offset (h i : Nat) := (i + 13 - h%13)%13

theorem place (h j : Nat) (lt : j<13) : offset h ((h+j)%13) = j := by
  unfold offset
  omega

theorem locate (h j : Nat) (lt : j<13) : (h+offset h j)%13 = j := by
  unfold offset
  omega

def mix (h n : Nat) (x y : Pattern) : Pattern :=
  fun i => if offset h i < n then y i else x i

theorem start (h : Nat) (x y : Pattern) : mix h 0 x y = x := by
  funext i
  simp [mix]

theorem stop (h : Nat) (x y : Pattern) : mix h 13 x y = y := by
  funext i
  exact if_pos (show offset h i < 13 by unfold offset;omega)

theorem one (h n : Nat) (x y : Pattern) :
    Apart (mix h n x y) (mix h (n+1) x y) (h+n) := by
  intro j hj ne
  have d : offset h j ≠ n := fun e => ne (e ▸ (locate h j hj).symm)
  unfold mix
  split <;> split <;> first | rfl | omega

/-- The update law for the eleven interior sites. -/
def Inside (h : Nat) (x y : Pattern) :=
  ∀ j < 11, y ((h+j)%13) =
    localRule (x ((h+j)%13)) (x ((h+j+1)%13)) (x ((h+j+2)%13))

variable {x y : Pattern} {h s n : Nat}

theorem at_gate (b : Inside h x y) (p : n<11) :
    mix h (n+1) x y ((h+n)%13) =
      localRule (mix h n x y ((h+n)%13))
        (mix h n x y ((h+n+1)%13)) (mix h n x y ((h+n+2)%13)) := by
  have e := b n p
  unfold mix
  simp only [Nat.add_assoc,place h n (by omega),place h (n+1) (by omega),
    place h (n+2) (by omega),if_pos (show n < n+1 by omega),if_neg (show ¬n<n by omega),
    if_neg (show ¬n+1<n by omega),if_neg (show ¬n+2<n by omega)] at *
  exact e

theorem at_inverse (b : Inside h x y) (p : n<11) :
    mix h n x y ((h+n)%13) =
      localRule (mix h (n+1) x y ((h+n)%13))
        (mix h (n+1) x y ((h+n+1)%13)) (mix h (n+1) x y ((h+n+2)%13)) := by
  have a := one h n x y
  rw [←a ((h+n+1)%13) (by omega) (by omega),←a ((h+n+2)%13) (by omega) (by omega),
    at_gate b p]
  simp [localRule,Bool.xor_assoc]

def advance (h s : Nat) : Nat → Nat
  | 0 => s
  | j+1 => gate (h+j) (advance h s j)

def retreat (h s : Nat) : Nat → Nat
  | 0 => s
  | j+1 => retreat h (gate (h+j) s) j

theorem forward (b : Inside h x y) (p : n≤11) (a : Has s x) :
    Has (advance h s n) (mix h n x y) := by
  induction n with
  | zero => rw [start];exact a
  | succ n ih =>
    exact gated (one h n x y) (at_gate b (by omega)) (ih (by omega))

theorem backward (b : Inside h x y) (p : n≤11) (a : Has s (mix h n x y)) :
    Has (retreat h s n) x := by
  induction n generalizing s with
  | zero => rw [start] at a;exact a
  | succ n ih =>
    exact ih (by omega) (gated (one h n x y).symm (at_inverse b (by omega)) a)

def free (h s : Nat) := forget (h+12) (forget (h+11) s)
def push (h s : Nat) := free h (advance h s 11)
def pull (h s : Nat) := retreat h (forget (h+11) (forget (h+12) s)) 11

theorem pushed (b : Inside h x y) (a : Has s x) : Has (push h s) y := by
  have m := forward b (show 11≤11 by decide) a
  have l := loose (one h 11 x y) m
  have r := loose (one h 12 x y) l
  rw [stop] at r
  exact r

theorem pulled (b : Inside h x y) (a : Has s y) : Has (pull h s) x := by
  have r := (one h 12 x y).symm
  rw [stop] at r
  have m := loose (one h 11 x y).symm (loose r a)
  exact backward b (show 11≤11 by decide) m

end Rule30.StripBits
