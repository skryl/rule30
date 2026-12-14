import Rule30.TransitCatalog

/-!
A single forbidden word at each starting offset reduces the number
of possible prefixes of length n. The forbidden words may vary with
the offset. The bound is the number of binary words of length n
avoiding a run of m zeros.
-/
namespace Rule30.Transit.Capacity
open Arithmetic

/-- The third argument counts how many more consecutive matches
will finish a forbidden word. A mismatch restarts the test. -/
def budget (m : Nat) : Nat → Nat → Nat
  | _, 0 => 0
  | 0, _+1 => 1
  | n+1, r+1 => budget m n m + budget m n r

def cap (m n : Nat) := budget m n m

theorem full (m n r : Nat) (a : n < m) (b : n < r) :
    budget m n r = 2^n := by
  induction n generalizing r with
  | zero => cases r <;> first | rfl | omega
  | succ n ih =>
    cases r with
    | zero => omega
    | succ r =>
      rw [budget,ih _ (by omega) (by omega),ih _ (by omega) (by omega),Nat.pow_succ,Nat.mul_two]

theorem first_loss (m : Nat) : cap m m + 1 = 2^m := by
  have aux (r : Nat) (h : r ≤ m) : budget m r r + 1 = 2^r := by
    induction r with
    | zero => rfl
    | succ r ih =>
      rw [budget, Nat.add_assoc, ih (by omega),full _ _ _ (by omega) (by omega),
        Nat.pow_succ,Nat.mul_two]
  exact aux m (Nat.le_refl _)

def Matches (n : Nat) (a b : Tape) : Prop := ∀ i, i < n → a i = b i

def atOffset (w : Nat → Tape) (t s : Nat) : Tape := fun j => w t (s+j)

/-- The forbidden word may depend on the offset but must be absent
from every time row in the family. -/
def Avoid (w : Nat → Tape) (m : Nat) : Prop :=
  ∀ s, ∃ a, ∀ t, ¬ Matches m a (atOffset w t s)

def Encodes (w : Nat → Tape) (n s c : Nat) (P : Nat → Prop) : Prop :=
  ∃ f : Nat → Nat, (∀ t, P t → f t < c) ∧
    ∀ t u, P t → P u → f t = f u → Matches n (atOffset w t s) (atOffset w u s)

private theorem shift {w : Nat → Tape} {t s n : Nat} {a : Tape} :
    Matches (n+1) a (atOffset w t s) ↔
      a 0 = w t s ∧ Matches n (fun i => a (i+1)) (atOffset w t (s+1)) := by
  constructor
  · intro h
    refine ⟨h 0 (by omega),fun i hi => ?_⟩
    have q := h (i+1) (by omega)
    unfold atOffset at q ⊢
    rwa [show s+(i+1)=s+1+i by omega] at q
  · rintro ⟨e,h⟩ i hi
    cases i with
    | zero => exact e
    | succ i =>
      have j := h i (by omega)
      unfold atOffset at j ⊢
      rwa [show s+(i+1)=s+1+i by omega]

private theorem glue {w : Nat → Tape} {t u s n : Nat}
    (e : w t s = w u s) (h : Matches n (atOffset w t (s+1)) (atOffset w u (s+1))) :
    Matches (n+1) (atOffset w t s) (atOffset w u s) := by
  refine shift.mpr ⟨e,fun i hi => ?_⟩
  unfold atOffset at *
  dsimp only
  rw [show s+(i+1)=s+1+i by omega]
  exact h i hi

theorem encode_from {w : Nat → Tape} {m : Nat} (h : Avoid w m) (n s r : Nat) (a : Tape) :
    Encodes w n s (budget m n r) (fun t => ¬ Matches r a (atOffset w t s)) := by
  induction n generalizing s r a with
  | zero =>
    refine ⟨fun _ => 0,fun t p => ?_,fun _ _ _ _ _ i hi => by omega⟩
    cases r with
    | zero => exact False.elim (p (fun _ hi => by omega))
    | succ r => exact Nat.lt_succ_self 0
  | succ n ih =>
    cases r with
    | zero =>
      have no (t : Nat) : Matches 0 a (atOffset w t s) := fun _ h => by omega
      exact ⟨fun _ => 0,fun t p => False.elim (p (no t)),fun t _ p => False.elim (p (no t))⟩
    | succ r =>
      obtain ⟨b,g⟩ := h (s+1)
      obtain ⟨f,p,u⟩ := ih (s+1) m b
      obtain ⟨j,q,v⟩ := ih (s+1) r (fun i => a (i+1))
      let K := budget m n m
      let z (t : Nat) := if a 0 = w t s then K + j t else f t
      have start (t : Nat) : f t < K := p _ (g t)
      have more (t : Nat) (bad : ¬ Matches (r+1) a (atOffset w t s))
          (eq : a 0 = w t s) : ¬ Matches r (fun i => a (i+1)) (atOffset w t (s+1)) :=
        fun yes => bad (shift.mpr ⟨eq,yes⟩)
      refine ⟨z,fun t pt => ?_,fun t l pt pl same => ?_⟩
      · rw [budget]
        change z t < K + _
        unfold z
        split
        · rename_i e
          exact Nat.add_lt_add_left (q _ (more t pt e)) _
        · exact Nat.lt_of_lt_of_le (start t) (Nat.le_add_right _ _)
      · unfold z at same
        split at same <;> split at same
        · rename_i e d
          exact glue (e.symm.trans d) (v _ _ (more t pt e) (more l pl d) (Nat.add_left_cancel same))
        · have := start l
          omega
        · have := start t
          omega
        · rename_i e d
          have eq : w t s = w l s :=
            (show ∀ a b c : Bool, a ≠ b → a ≠ c → b = c by decide) _ _ _ e d
          exact glue eq (u _ _ (g t) (g l) same)

theorem encode {w : Nat → Tape} {m : Nat} (h : Avoid w m) (n s : Nat) :
    Encodes w n s (cap m n) (fun _ => True) := by
  obtain ⟨a,k⟩ := h s
  obtain ⟨f,u,v⟩ := encode_from h n s m a
  exact ⟨f,fun t _ => u _ (k t),fun t r _ _ => v _ _ (k t) (k r)⟩

/-- A family of c+1 pairwise distinct width-n words in time order
chosen by a sampling function. -/
def Exceeds (w : Nat → Tape) (n s c : Nat) : Prop :=
  ∃ sample : Nat → Nat, ∀ i j, i < j → j ≤ c →
    ¬ Matches n (atOffset w (sample i) s) (atOffset w (sample j) s)

theorem upper {w : Nat → Tape} {m : Nat} (h : Avoid w m) (n s : Nat) :
    ¬ Exceeds w n s (cap m n) := by
  rintro ⟨sample,p⟩
  obtain ⟨f,u,v⟩ := encode h n s
  obtain ⟨i,j,lt,le,d⟩ :=
    Cascade.duplicate (cap m n) (fun i => f (sample i)) (fun _ => u _ trivial)
  exact p i j lt le (v _ _ trivial trivial d)

end Rule30.Transit.Capacity
