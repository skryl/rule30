import Rule30.TransitActionCodes
import Rule30.TransitDivisor

/-!
A row of 2^d experiments in a single width-(m+d+1) action table.
Vary the d boundary inputs and fix the other data cells. A missing
physical transition excludes one m-bit output at every address.
-/
namespace Rule30.Transit.Experiments
open Arithmetic StripBits
open Controlled.Exact.Codes (numeric representative countBits indexWord)
open Capacity.PairBound (joint apart skip skip_lt skip_eq)

def width (m d : Nat) := m+d+1
def input (m d : Nat) (x : X) (b : Nat) : Tape := fun i =>
  if i < d then b.testBit i else x.val (m+d-i)
def out (m d : Nat) (x : X) (w : Word) (b : Nat) : Tape := fun i =>
  scan w (input m d x b) (m+d-i)

def Block (m : Nat) (x y : X) :=
  ∀ z t, Near m x z → Near m y (steps z t) → False

def PhysicalWord (w : Word) := ∃ z t, path z t = w

theorem addr {m d b : Nat} {x : X} (lt : b < 2^d) :
    number (input m d x b) d = b :=
  (numeric.mpr (show Agree d (input m d x b) b.testBit from fun _ hi => if_pos hi)).trans
    (representative lt)

theorem blocked {m d : Nat} {x y : X} {w : Word} (h : Block m x y)
    (e : PhysicalWord w) (b : Nat) :
    number y.val m ≠ number (out m d x w b) m := by
  obtain ⟨z,t,rfl⟩ := e
  intro eq
  apply h (data (width m d) (input m d x b) z) t
  · intro i hi
    simp only [data,width,if_pos (show i<m+d+1 by omega),Nat.add_sub_cancel,
      input,if_neg (show ¬m+d-i<d by omega),show m+d-(m+d-i)=i by omega]
  rw [steps_data]
  intro i hi
  simp only [data,width,if_pos (show i<m+d+1 by omega),Nat.add_sub_cancel]
  exact numeric.mp eq _ hi

def pack (r : Nat) (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n+1 => pack r f n * r + f n

theorem pack_lt {r : Nat} {f : Nat → Nat} (lt : ∀ i, f i < r) (n : Nat) :
    pack r f n < r^n := by
  induction n with
  | zero => exact Nat.zero_lt_one
  | succ n ih => rw [pack,Nat.pow_succ];exact joint ih (lt n)

theorem pack_eq {r n : Nat} {f g : Nat → Nat} (a : ∀ i, f i < r) (b : ∀ i, g i < r)
    (e : pack r f n = pack r g n) : ∀ i, i < n → f i = g i := by
  induction n with
  | zero => intro _ h; omega
  | succ n ih =>
    rw [pack,pack] at e
    obtain ⟨u,v⟩ := apart (a _) (b _) e
    intro i hi
    by_cases eq : i=n
    · subst i;exact v
    exact ih u i (by omega)

def digit (m d : Nat) (x y : X) (w : Word) (b : Nat) :=
  skip (number y.val m) (number (out m d x w b) m)
def store (m d : Nat) (x y : X) (w : Word) :=
  pack (2^m-1) (digit m d x y w) (2^d)

theorem digit_lt {m d : Nat} {x y : X} {w : Word} (h : Block m x y) (u : PhysicalWord w)
    (b : Nat) : digit m d x y w b < 2^m-1 :=
  skip_lt (small _ _) (small _ _) (blocked h u _)

theorem store_lt {m d : Nat} {x y : X} {w : Word} (h : Block m x y) (u : PhysicalWord w) :
    store m d x y w < (2^m-1)^(2^d) :=
  pack_lt (digit_lt h u) _

theorem store_equal {m d : Nat} {x y : X} {u v : Word} (h : Block m x y)
    (a : PhysicalWord u) (b : PhysicalWord v) (s : store m d x y u = store m d x y v)
    (j : Nat) (lt : j < 2^d) : Agree m (out m d x u j) (out m d x v j) :=
  numeric.mp (skip_eq (blocked h a _) (blocked h b _)
    (pack_eq (digit_lt h a) (digit_lt h b) s _ lt))

def sample (m c b i : Nat) := c.testBit (m*b+i)

theorem sample_eq {m d c k : Nat} (u : c < 2^(m*2^d)) (v : k < 2^(m*2^d))
    (eq : ∀ b, b < 2^d → Agree m (sample m c b) (sample m k b)) : c = k := by
  apply Nat.eq_of_testBit_eq
  intro j
  by_cases lt : j < m*2^d
  · have pos : 0 < m := by
      by_cases z : m=0
      · simp [z] at lt
      omega
    have q : j/m < 2^d := by
      apply Nat.lt_of_not_ge
      intro e
      have p := Nat.mul_le_mul_left m e
      have r := Nat.mod_add_div j m
      omega
    have z := eq _ q _ (Nat.mod_lt j pos)
    unfold sample at z
    rwa [Nat.add_comm,Nat.mod_add_div] at z
  have p := Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_of_not_gt lt)
  rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le u p),
    Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le v p)]

end Rule30.Transit.Experiments
