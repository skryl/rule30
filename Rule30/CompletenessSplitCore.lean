import Std

/-!
Two-variable functional completeness in the sense of Castronuovo,
Dennunzio and Margara, arXiv:2610.34096v1, §§2.2 and 2.5.  The rules
here are Boolean local functions of arbitrary positive arity.  The
examples use neither Rule 30 nor any other elementary rule.

A ring is represented by its periodic lift to the integers.  Modulus 0
denotes the line, since i % 0 = i.  The two input bits vary together
over all four possibilities at a fixed space-time coordinate.
-/
namespace Rule30.CompletenessSplit

inductive Pin where
  | low | high | x | y
  deriving DecidableEq, Repr

abbrev Seed := Int → Pin
abbrev Truth := Bool → Bool → Bool
abbrev Field := Int → Bool
abbrev Rule (n : Nat) := (Fin n → Bool) → Bool

def Pin.eval : Pin → Truth
  | .low, _, _ => false
  | .high, _, _ => true
  | .x, a, _ => a
  | .y, _, b => b

def Line (p : Seed) : Prop :=
  ∃ c : Pin, (c = .low ∨ c = .high) ∧
    ∃ lo hi : Int, ∀ i, i < lo ∨ hi ≤ i → p i = c

def Periodic (N : Nat) (p : Seed) : Prop :=
  ∀ i j : Int, i % N = j % N → p i = p j

def Once (N : Nat) (p : Seed) (c : Pin) : Prop :=
  ∃ i : Int, ∀ j : Int, p j = c ↔ j % N = i % N

def Simple (N : Nat) (p : Seed) : Prop :=
  Periodic N p ∧ Once N p .x ∧ Once N p .y

variable {n N : Nat} {p : Seed}

def left (n : Nat) : Nat := (n-1)/2

def tick (f : Rule n) (u : Field) (i : Int) : Bool :=
  f (fun j => u (i - left n + j.val))

def run (f : Rule n) (u : Field) : Nat → Field
  | 0 => u
  | t+1 => tick f (run f u t)

def see (f : Rule n) (p : Seed) (t : Nat) (i : Int) : Truth :=
  fun x y => run f (fun j => (p j).eval x y) t i

def Complete (f : Rule n) (p : Seed) : Prop :=
  ∀ g : Truth, ∃ t i, ∀ x y, see f p t i x y = g x y

def Universal (f : Rule n) := ∃ p, Line p ∧ Complete f p
def Strong (f : Rule n) := ∃ p, Line p ∧ Simple 0 p ∧ Complete f p
def Cyclic (f : Rule n) := ∃ N p, n ≤ N ∧ Periodic N p ∧ Complete f p
def StrongCyclic (f : Rule n) := ∃ N p, n ≤ N ∧ Simple N p ∧ Complete f p

theorem shifted (a b c : Int) (e : a % N = b % N) :
    (a+c) % N = (b+c) % N := by
  rw [Int.add_emod, Int.add_emod b, e]

theorem periodic_see {f : Rule n} (h : Periodic N p) (t : Nat) (a b : Int)
    (e : a % N = b % N) (x y : Bool) : see f p t a x y = see f p t b x y := by
  induction t generalizing a b with
  | zero => simp [see, run, h a b e]
  | succ t ih =>
    unfold see
    rw [run]
    unfold tick
    apply congrArg f
    funext j
    apply ih
    rw [Int.sub_eq_add_neg, Int.sub_eq_add_neg]
    exact shifted _ _ _ (shifted _ _ _ e)

/-- Truth table number, with the 00 entry in the low bit. -/
def tab (k : Nat) : Truth := fun a b => k.testBit (2*a.toNat + b.toNat)

def number (u v w z : Bool) : Nat :=
  u.toNat + 2*v.toNat + 4*w.toNat + 8*z.toNat

theorem all_tables (g : Truth) : ∃ k : Fin 16, ∀ a b, tab k.val a b = g a b := by
  have small : ∀ u v w z, number u v w z < 16 := by decide +kernel
  have h : ∀ u v w z a b : Bool,
      tab (number u v w z) a b = (if a then if b then z else w else if b then v else u) := by
    decide +kernel
  refine ⟨⟨_,small (g false false) (g false true) (g true false) (g true true)⟩, ?_⟩
  intro a b
  rw [h]
  cases a <;> cases b <;> rfl

def Essential (g : Truth) : Prop :=
  (∃ b, g false b ≠ g true b) ∧ (∃ a, g a false ≠ g a true)

instance (g : Truth) : Decidable (Essential g) := by unfold Essential; infer_instance

def target (r : Fin 10) : Truth :=
  tab ([1,2,4,6,7,8,9,11,13,14].getD r.val 0)

theorem needed : ∀ i, Essential (target i) := by decide +kernel

theorem distinct : ∀ i j, (∀ a b, target i a b = target j a b) → i = j := by
  decide +kernel

private theorem bound {a b : Nat} (g : Fin a → Fin b)
    (inj : ∀ i j, g i = g j → i = j) : a ≤ b := by
  induction a generalizing b with
  | zero => omega
  | succ a ih =>
    cases b with
    | zero => exact Fin.elim0 (g 0)
    | succ b =>
      have ne (i : Fin a) : (g i.succ).val ≠ (g 0).val := by
        intro h
        exact Fin.succ_ne_zero i (inj i.succ 0 (Fin.ext h))
      let shrink (i : Fin a) : Fin b :=
        ⟨if (g i.succ).val < (g 0).val then (g i.succ).val else (g i.succ).val-1,
          by have := ne i; split <;> omega⟩
      apply Nat.succ_le_succ
      apply ih shrink
      intro i j h
      have eq := congrArg Fin.val h
      dsimp [shrink] at eq
      have ii := ne i
      have jj := ne j
      have e : (g i.succ).val = (g j.succ).val := by split at eq <;> split at eq <;> omega
      exact Fin.succ_inj.mp (inj _ _ (Fin.ext e))

theorem capacity {m : Nat} (views : Fin m → Truth)
    (h : ∀ i, ∃ j, ∀ a b, views j a b = target i a b) : 10 ≤ m := by
  let g i := Classical.choose (h i)
  have ok (i a b) : views (g i) a b = target i a b := Classical.choose_spec (h i) a b
  apply bound g
  intro i j e
  exact distinct i j (fun a b => by rw [← ok, ← ok, e])

def Dies (f : Rule n) : Prop := ∀ u i, tick f (tick f u) i = false

def First (f : Rule n) (p : Seed) (g : Truth) (i : Int) : Prop :=
  ∀ a b, see f p 1 i a b = g a b

variable {f : Rule n} {g : Truth} {i : Int}

theorem first (h : Dies f) (c : Complete f p) (e : Essential g) :
    ∃ i, First f p g i := by
  obtain ⟨t, i, atSite⟩ := c g
  obtain ⟨⟨b, hb⟩, ⟨a, ha⟩⟩ := e
  rw [← atSite, ← atSite] at hb ha
  match t with
  | 0 =>
    cases z : p i <;> simp [see, run, z, Pin.eval] at ha hb
  | 1 => exact ⟨i, atSite⟩
  | _+2 => simp [see, run, h _ _] at hb

theorem both (e : Essential g) (z : First f p g i) :
    (∃ j : Fin n, p (i-left n+j.val) = .x) ∧
    (∃ j : Fin n, p (i-left n+j.val) = .y) := by
  obtain ⟨⟨b, hb⟩, ⟨a, ha⟩⟩ := e
  unfold First at z
  rw [← z, ← z] at hb ha
  constructor
  · apply Classical.byContradiction
    intro no
    apply hb
    apply congrArg f
    funext j
    rw [run, run]
    cases v : p (i-left n+j.val) with
    | x => exact False.elim (no ⟨j, v⟩)
    | low | high | y => rfl
  · apply Classical.byContradiction
    intro no
    apply ha
    apply congrArg f
    funext j
    rw [run, run]
    cases v : p (i-left n+j.val) with
    | y => exact False.elim (no ⟨j, v⟩)
    | low | high | x => rfl

/-- The ten binary functions must all fit into windows containing x. -/
theorem width (h : Dies f) (s : Simple N p) (c : Complete f p) : 10 ≤ n := by
  obtain ⟨ix, ux⟩ := s.2.1
  apply capacity (fun j : Fin n => see f p 1 (ix + (↑(left n) - j.val)))
  intro k
  obtain ⟨i, hi⟩ := first h c (needed k)
  obtain ⟨j, hj⟩ := (both (needed k) hi).1
  have eq := shifted _ _ (↑(left n) - j.val) ((ux _).mp hj)
  rw [show i - ↑(left n) + j.val + (↑(left n) - j.val) = i by omega] at eq
  exact ⟨j, fun a b => (periodic_see s.1 1 _ _ eq.symm a b).trans (hi a b)⟩

end Rule30.CompletenessSplit
