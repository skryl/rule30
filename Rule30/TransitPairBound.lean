import Rule30.TransitCapacity

/-!
Count binary words with a forbidden pair of blocks. The separation
may be much larger than the size of either block. Recording the two
blocks together saves one out of every 2^(2m) codes.
-/
namespace Rule30.Transit.Capacity.PairBound
open Arithmetic

def Avoids (m h : Nat) (x y a : Tape) : Prop :=
  ∀ j, ¬ ((∀ i, i < m → x i = a (j+i)) ∧
      (∀ i, i < m → y i = a (j+i+h)))

theorem joint {a b r s : Nat} (u : a < r) (v : b < s) : a*s+b < r*s := by
  have q := Nat.mul_le_mul_right s u
  rw [Nat.succ_mul] at q
  omega

theorem apart {a b c d s : Nat} (u : b < s) (v : d < s)
    (e : a*s+b = c*s+d) : a=c ∧ b=d := by
  have n : ¬ a < c := fun h => by have := joint h u;omega
  have t : ¬ c < a := fun h => by have := joint h v;omega
  have r : a=c := by omega
  rw [r] at e
  exact ⟨r,Nat.add_left_cancel e⟩

def bits (x : Tape) : Nat → Nat
  | 0 => 0
  | n+1 => bits x n * 2 + (x n).toNat

theorem bits_lt (x : Tape) (n : Nat) : bits x n < 2^n := by
  induction n with
  | zero => exact Nat.zero_lt_one
  | succ n ih =>
    rw [bits,Nat.pow_succ]
    exact joint ih (by cases x n <;> decide)

theorem bits_eq {x y : Tape} {n : Nat} (e : bits x n = bits y n) :
    Matches n x y := by
  induction n with
  | zero => intro _ h;omega
  | succ n ih =>
    rw [bits,bits] at e
    obtain ⟨p,q⟩ := apart (show (x n).toNat < 2 by cases x n <;> decide)
      (by cases y n <;> decide) e
    intro i hi
    by_cases k : i=n
    · subst i
      cases u : x n <;> cases v : y n <;> simp [u,v,Bool.toNat] at q ⊢
    exact ih p i (by omega)

/-- Compress all integers above the omitted code one place downward. -/
def skip (w z : Nat) := if w < z then z-1 else z

theorem skip_lt {z w M : Nat} (u : w < M) (v : z < M) (p : w ≠ z) :
    skip w z < M-1 := by unfold skip;split <;> omega

theorem skip_eq {a b w : Nat} (p : w ≠ a) (q : w ≠ b) (e : skip w a = skip w b) :
    a=b := by unfold skip at e;split at e <;> split at e <;> omega

def pair (m : Nat) (x y : Tape) := bits x m * 2^m + bits y m
def rate (m : Nat) := 2^(m+m)-1
def block (a : Tape) (i : Nat) : Tape := fun r => a (i+r)
def both (m h : Nat) (a : Tape) (j : Nat) :=
  pair m (block a j) (block a (j+h))

theorem pair_lt (m : Nat) (x y : Tape) : pair m x y < 2^(m+m) := by
  rw [Nat.pow_add]
  exact joint (bits_lt _ _) (bits_lt _ _)

theorem pair_eq {m : Nat} {x y u v : Tape} (e : pair m x y = pair m u v) :
    Matches m x u ∧ Matches m y v := by
  obtain ⟨r,s⟩ := apart (bits_lt y m) (bits_lt v m) e
  exact ⟨bits_eq r,bits_eq s⟩

theorem Avoids.ne {m h : Nat} {x y a : Tape} (u : Avoids m h x y a) (j : Nat) :
    pair m x y ≠ both m h a j := by
  intro e
  obtain ⟨p,q⟩ := pair_eq e
  apply u j
  exact ⟨p,fun i hi => by rw [show j+i+h=j+h+i by omega];exact q i hi⟩

def groups (m h : Nat) (x y a : Tape) : Nat → Nat
  | 0 => 0
  | q+1 => groups m h x y a q * rate m + skip (pair m x y) (both m h a (m*q))

theorem groups_lt {m h : Nat} {x y a : Tape} (u : Avoids m h x y a) (q : Nat) :
    groups m h x y a q < rate m ^ q := by
  induction q with
  | zero => exact Nat.zero_lt_one
  | succ q ih =>
    rw [groups,Nat.pow_succ]
    exact joint ih (skip_lt (pair_lt _ _ _) (pair_lt _ _ _) (u.ne _))

theorem groups_eq {m h q : Nat} {x y a b : Tape}
    (u : Avoids m h x y a) (v : Avoids m h x y b)
    (e : groups m h x y a q = groups m h x y b q) :
    ∀ i, i < m*q → a i = b i ∧ a (h+i) = b (h+i) := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [groups,groups] at e
    obtain ⟨r,s⟩ := apart (skip_lt (pair_lt _ _ _) (pair_lt _ _ _) (u.ne (m*q)))
      (skip_lt (pair_lt _ _ _) (pair_lt _ _ _) (v.ne (m*q))) e
    obtain ⟨c,d⟩ := pair_eq (skip_eq (u.ne _) (v.ne _) s)
    rw [Nat.mul_succ]
    intro i hi
    by_cases t : i < m*q
    · exact ih r i t
    have l : i-m*q < m := by omega
    have p := c _ l
    have z := d _ l
    unfold block at p z
    rw [show m*q+(i-m*q)=i by omega] at p
    rw [show m*q+h+(i-m*q)=h+i by omega] at z
    exact ⟨p,z⟩

def size (m k q : Nat) := rate m ^ q * 2^(k-(m*q+m*q))

def code (m k q h : Nat) (x y a : Tape) :=
  (groups m h x y a q * 2^(h-m*q) + bits (block a (m*q)) (h-m*q)) *
    2^(k-(h+m*q)) + bits (block a (h+m*q)) (k-(h+m*q))

theorem code_lt {m k q h : Nat} {x y a : Tape}
    (p : m*q ≤ h) (r : h+m*q ≤ k) (u : Avoids m h x y a) :
    code m k q h x y a < size m k q := by
  unfold size
  rw [show k-(m*q+m*q)=(h-m*q)+(k-(h+m*q)) by omega,Nat.pow_add,← Nat.mul_assoc]
  exact joint (joint (groups_lt u q) (bits_lt _ _)) (bits_lt _ _)

theorem code_eq {m k q h : Nat} {x y a b : Tape}
    (u : Avoids m h x y a) (v : Avoids m h x y b)
    (e : code m k q h x y a = code m k q h x y b) : Matches k a b := by
  obtain ⟨f,g⟩ := apart (bits_lt (block a (h+m*q)) (k-(h+m*q)))
    (bits_lt (block b (h+m*q)) (k-(h+m*q))) e
  obtain ⟨r,s⟩ := apart (bits_lt (block a (m*q)) (h-m*q))
    (bits_lt (block b (m*q)) (h-m*q)) f
  intro i hi
  by_cases t : i < m*q
  · exact (groups_eq u v r i t).1
  by_cases z : i < h
  · have o := bits_eq s (i-m*q) (by omega)
    unfold block at o
    rwa [show m*q+(i-m*q)=i by omega] at o
  by_cases d : i < h+m*q
  · have o := (groups_eq u v r (i-h) (by omega)).2
    rwa [show h+(i-h)=i by omega] at o
  have o := bits_eq g (i-(h+m*q)) (by omega)
  unfold block at o
  rwa [show h+m*q+(i-(h+m*q))=i by omega] at o

end Rule30.Transit.Capacity.PairBound
