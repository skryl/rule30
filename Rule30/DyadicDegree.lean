import Rule30.DyadicFactor

/-!
The toggle of level n has full Boolean degree n in the preceding
raw digits. Its truth table has odd parity. In particular it cannot
be an XOR of terms each missing even one of those digits.
-/
namespace Rule30.Dyadic

def set (u : Bits) (i : Nat) (a : Bool) : Bits := fun j => if j=i then a else u j

def diff (f : Bits → Bool) (i : Nat) (u : Bits) := f (set u i false) ^^ f (set u i true)

/-- XOR over a complete n-dimensional Boolean cube. -/
def mixed : Nat → (Bits → Bool) → Bits → Bool
  | 0,f => f
  | n+1,f => mixed n (diff f n)

def Uses (n : Nat) (f : Bits → Bool) := ∀ u v, Same n u v → f u=f v

def Missing (i : Nat) (f : Bits → Bool) :=
  ∀ u, f (set u i false)=f (set u i true)

inductive Proper (n : Nat) : (Bits → Bool) → Prop where
  | miss {f : Bits → Bool} {i : Nat} : i<n → Missing i f → Proper n f
  | xor {f g : Bits → Bool} : Proper n f → Proper n g → Proper n (fun u => f u ^^ g u)

variable {n i : Nat} {f g : Bits → Bool}

theorem Uses.reduce (h : Uses (n+1) f) : Uses n (diff f n) := by
  intro u v e
  have a (z : Bool) : Same (n+1) (set u n z) (set v n z) := by
    intro j hj
    rw [set,set]
    split
    · rfl
    · exact e _ (by omega)
  rw [diff,diff,h _ _ (a false),h _ _ (a true)]

theorem mixed_zero (n : Nat) (u : Bits) : mixed n (fun _ => false) u=false := by
  induction n with
  | zero => rfl
  | succ n ih => exact ih

theorem mixed_xor (n : Nat) (f g : Bits → Bool) (u : Bits) :
    mixed n (fun v => f v ^^ g v) u=(mixed n f u ^^ mixed n g u) := by
  induction n generalizing f g with
  | zero => rfl
  | succ n ih =>
    have a : diff (fun v => f v ^^ g v) n=(fun v => diff f n v ^^ diff g n v) := by
      funext v
      simp [diff,Bool.xor_assoc,Bool.xor_comm,Bool.xor_left_comm]
    rw [mixed,a,ih,mixed,mixed]

theorem Missing.reduce (h : Missing i f) (lt : i<n) : Missing i (diff f n) := by
  intro u
  have a (x y : Bool) : set (set u i x) n y=set (set u n y) i x := by
    funext j;unfold set;split <;> split <;> first | rfl | omega
  rw [diff,diff,a,a,a,a,h,h]

theorem Missing.zero (h : Missing i f) (lt : i<n) (u : Bits) : mixed n f u=false := by
  induction n generalizing f with
  | zero => omega
  | succ n ih =>
    rw [mixed]
    by_cases e : i=n
    · subst i
      have z : diff f n=(fun _ => false) := by funext v;rw [diff,h v,Bool.xor_self]
      rw [z,mixed_zero]
    exact ih (h.reduce (by omega)) (by omega)

theorem Proper.zero (h : Proper n f) (u : Bits) : mixed n f u=false := by
  induction h with
  | miss lt h => exact h.zero lt u
  | xor a b p q => rw [mixed_xor,p,q];rfl

/-- XOR over a dyadic interval of checkpoints. -/
def total : Nat → (Nat → Bool) → Nat → Bool
  | 0,f => f
  | n+1,f => fun m => total n f m ^^ total n f (m+2^n)

theorem total_xor (n : Nat) (f g : Nat → Bool) (m : Nat) :
    total n (fun j => f j ^^ g j) m=(total n f m ^^ total n g m) := by
  induction n generalizing m with
  | zero => rfl
  | succ n ih =>
    simp only [total,ih]
    simp [Bool.xor_assoc,Bool.xor_comm,Bool.xor_left_comm]

theorem shifted (f : Nat → Bool) (n m s : Nat) :
    total n (fun j => f (j+s)) m=total n f (m+s) := by
  induction n generalizing m with
  | zero => rfl
  | succ n ih =>
    simp only [total,ih]
    rw [show m+2^n+s=m+s+2^n by omega]

theorem telescope (f : Nat → Bool) (n m : Nat) :
    total n (fun j => f j ^^ f (j+1)) m=(f m ^^ f (m+2^n)) := by
  induction n generalizing m with
  | zero => rfl
  | succ n ih =>
    simp only [total,ih]
    rw [show m+2^n+2^n=m+2^(n+1) by rw [Nat.pow_succ];omega]
    simp [Bool.xor_assoc]

theorem Cycle.split (c : Cycle) (h : Uses (n+1) f) (m : Nat) :
    diff f n (c.read m)=(f (c.read m) ^^ f (c.read (m+2^n))) := by
  have a : f (set (c.read m) n (c.read m n))=f (c.read m) := by
    apply h
    intro j _
    rw [set]
    split
    · subst j;rfl
    rfl
  have b : f (set (c.read m) n (!c.read m n))=f (c.read (m+2^n)) := by
    apply h
    intro j hj
    rw [set]
    split
    · subst j;rw [c.turn]
    exact (c.prior _ _ _ (by omega)).symm
  cases e : c.read m n <;> rw [e] at a b <;> simp only [Bool.not_false,Bool.not_true] at b
  · rw [diff,a,b]
  rw [diff,a,b,Bool.xor_comm]

theorem Cycle.parity (c : Cycle) (h : Uses n f) (m : Nat) (u : Bits) :
    mixed n f u=total n (fun j => f (c.read j)) m := by
  induction n generalizing f with
  | zero => exact h _ _ (fun j hj => by omega)
  | succ n ih =>
    have a : (fun j => diff f n (c.read j)) =
        (fun j => f (c.read j) ^^ f (c.read (j+2^n))) := funext (c.split h)
    rw [mixed,ih h.reduce,a,total_xor,shifted (fun j => f (c.read j)) n m (2^n)]
    rfl

namespace Tower
variable (c : Tower)

theorem full (n : Nat) (u : Bits) : mixed n (fun v => c.trigger v n) u=true := by
  have h : Uses n (fun v => c.trigger v n) := fun _ _ e => c.control e
  have p := c.sequence.parity h 0 u
  have a : (fun j => c.trigger (c.sequence.read j) n) =
      (fun j => c.sequence.read j n ^^ c.sequence.read (j+1) n) :=
    funext (fun j => c.toggle j n)
  rw [p,a,telescope (fun j => c.sequence.read j n),c.sequence.turn]
  simp

theorem irreducible (n : Nat) : ¬Proper n (fun v => c.trigger v n) := by
  intro h
  have z := h.zero (fun _ => false)
  rw [c.full] at z
  contradiction

theorem essential (n i : Nat) (lt : i<n) :
    ∃ u : Bits, c.trigger (set u i false) n ≠ c.trigger (set u i true) n := by
  apply Classical.byContradiction
  intro h
  apply c.irreducible n
  exact Proper.miss lt (fun u => by exact Classical.byContradiction (fun e => h ⟨u,e⟩))

end Tower
end Rule30.Dyadic
