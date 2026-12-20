import Rule30.CompletenessSplitCore

/-!
Finite certificates for two-step nilpotence.  The high bit of a window
is the leftmost input.  A run of ones at time one gives a chain of
accepted windows, successive windows overlapping in n−1 places.
-/
namespace Rule30.CompletenessSplit

variable {n r : Nat} {words : List Nat} {u : Field} {i : Int}

def digit (n w j : Nat) : Bool := w.testBit (n-1-j)

def allow (n : Nat) (words : List Nat) : Rule n :=
  fun b => decide (∃ w ∈ words, ∀ j, b j = digit n w j.val)

def Window (n w : Nat) (u : Field) (i : Int) : Prop :=
  ∀ j : Fin n, u (i-left n+j.val) = digit n w j.val

theorem accepted (h : tick (allow n words) u i = true) :
    ∃ w ∈ words, Window n w u i := by
  unfold Window
  exact of_decide_eq_true h

def Overlap (n a b : Nat) : Prop :=
  ∀ j : Fin (n-1), digit n a (j.val+1) = digit n b j.val

instance (n a b : Nat) : Decidable (Overlap n a b) := by
  unfold Overlap
  infer_instance

theorem overlap {a b : Nat} (p : Window n a u i) (q : Window n b u (i+1)) :
    Overlap n a b := by
  intro j
  have s := p ⟨j.val+1, by omega⟩
  have t := q ⟨j.val, by omega⟩
  dsimp at s t
  rw [← s, ← t]
  congr 1
  omega

def Streak (n r w : Nat) : Prop :=
  ∃ j ∈ List.range n, j+r ≤ n ∧ ∀ k : Fin r, digit n w (j+k.val) = true

instance (n r w : Nat) : Decidable (Streak n r w) := by
  unfold Streak
  infer_instance

theorem dies_of_streak (all : ∀ w ∈ words, Streak n r w)
    (never : ∀ (u : Field) (j : Int), (∀ k : Fin r,
      tick (allow n words) u (j + k.val) = true) → False) :
    Dies (allow n words) := by
  intro u i
  cases b : tick (allow n words) (tick (allow n words) u) i with
  | false => rfl
  | true =>
    obtain ⟨w, hw, e⟩ := accepted b
    obtain ⟨j, _, fits, high⟩ := all w hw
    exfalso
    apply never u (i-left n+j)
    intro k
    have q := e ⟨j+k.val, by omega⟩
    simpa [Int.add_assoc, high k] using q

theorem two (all : ∀ w ∈ words, Streak n 2 w)
    (none : ∀ a ∈ words, ∀ b ∈ words, ¬ Overlap n a b) :
    Dies (allow n words) := by
  apply dies_of_streak all
  intro u j h
  obtain ⟨a, ha, p⟩ := accepted (show tick (allow n words) u j = true by simpa using h 0)
  obtain ⟨b, hb, q⟩ := accepted (h 1)
  exact none a ha b hb (overlap p q)

theorem three (all : ∀ w ∈ words, Streak n 3 w)
    (none : ∀ b ∈ words, (∀ a ∈ words, ¬ Overlap n a b) ∨
      (∀ c ∈ words, ¬ Overlap n b c)) :
    Dies (allow n words) := by
  apply dies_of_streak all
  intro u j h
  obtain ⟨a, ha, p⟩ := accepted (show tick (allow n words) u j = true by simpa using h 0)
  obtain ⟨b, hb, q⟩ := accepted (h 1)
  have z : tick (allow n words) u (j+1+1) = true := by
    rw [Int.add_assoc]
    exact h 2
  obtain ⟨c, hc, s⟩ := accepted z
  rcases none b hb with l | r
  · exact l a ha (overlap p q)
  · exact r c hc (overlap q s)

def tape (s : String) (i : Nat) : Pin :=
  match s.toList.getD i '0' with
  | 'x' => .x
  | 'y' => .y
  | '1' => .high
  | _ => .low

def ring (N : Nat) (s : String) : Seed :=
  fun i => tape s (i % N).toNat

theorem periodic_ring (N : Nat) (s : String) : Periodic N (ring N s) := by
  intro i j e
  unfold ring
  rw [e]

end Rule30.CompletenessSplit
