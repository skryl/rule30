import Rule30.ForwardLoomWeave

/-!
Testing whether a waiting strip can return after a prescribed number of ticks.
A ray j is site j+t on row t. Its two eastern neighbors determine
all the changes of the ray. Only the initial bit is free.
-/
namespace Rule30.ClockPassage
open Ruler (frame)

variable {d : Nat}

/-- Successive doubling computes the inclusive XOR of prefixes. -/
def fold (y : Nat) : Nat → Nat
  | 0 => y
  | k+1 => let a := fold y k; a ^^^ (a <<< (2^k))

def back (s : Nat → Bool) (d t : Nat) := decide (t ≥ d) && s (t-d)

private theorem split (s : Nat → Bool) (d t : Nat) :
    ((decide (t ≥ d) && (s (t-d) ^^ back s d (t-d)))) =
      (back s d t ^^ back s (2*d) t) := by
  by_cases e : t ≥ d
  · have q : t-d ≥ d ↔ t ≥ 2*d := by omega
    simp [back, e, q, show t-d-d = t-2*d by omega]
  · simp [back, e, show ¬ t ≥ 2*d by omega]

theorem fold_bit (s : Nat → Bool) (y : Nat)
    (h : ∀ t ≤ d, y.testBit t = (s t ^^ back s 1 t))
    (k t : Nat) (ht : t ≤ d) :
    (fold y k).testBit t = (s t ^^ back s (2^k) t) := by
  induction k generalizing t with
  | zero => exact h t ht
  | succ k ih =>
    simp only [fold, Nat.testBit_xor, Nat.testBit_shiftLeft, ih t ht, ih (t-2^k) (Nat.le_trans (Nat.sub_le _ _) ht)]
    rw [split, Nat.pow_succ, Nat.mul_comm _ 2, Bool.xor_assoc, ← Bool.xor_assoc (back s (2^k) t),
        Bool.xor_self, Bool.false_xor]

/-- The time word of one more ray, including the return bit. -/
def extend (d a b : Nat) (bit : Bool) : Nat := fold (((a ||| b) <<< 1) ^^^ bit.toNat) 11 % (2^(d+1))

def Trace (d : Nat) (x : Row) (j : Int) (a : Nat) :=
  ∀ t < d, frame x t j = a.testBit t

variable {x : Row} {j : Int} {a b : Nat}

theorem extend_bit (size : d < 2048) (h : Trace d x (j+1) a) (k : Trace d x (j+2) b) (t : Nat) (ht : t ≤ d) :
    (extend d a b (x j)).testBit t = frame x t j := by
  let s := fun i => frame x i j
  have p : ∀ i ≤ d, (((a ||| b) <<< 1) ^^^ (x j).toNat).testBit i = (s i ^^ back s 1 i) := by
    intro i hi
    cases i with
    | zero =>
      simp only [Nat.testBit_xor, Nat.testBit_shiftLeft, s, Ruler.origin, back]
      cases x j <;> rfl
    | succ i =>
      have z : (x j).toNat.testBit (i+1) = false := by
        rw [Nat.testBit_succ]
        cases x j <;> simp
      simp only [s, back, Nat.testBit_xor, Nat.testBit_shiftLeft, Nat.testBit_or, z,
        Nat.add_sub_cancel, show i+1 ≥ 1 by omega, decide_true, Bool.true_and,
        HiddenTile.advance, localRule, h i (by omega), k i (by omega)]
      cases frame x i j <;> simp
  unfold extend
  rw [Nat.testBit_mod_two_pow, decide_eq_true (show t < d+1 by omega), Bool.true_and, fold_bit s _ p _ _ ht]
  simp [back, s, show ¬ t ≥ 2048 by omega]

def near := 0xe6aaa2a8b9aaa8aa2
def far := 0x156ad2b4c55ab4ad3

/-- The first n rays immediately below j all have their initial values back. -/
def Returns (d : Nat) (x : Row) (j : Int) (n : Nat) :=
  ∀ i, j-(n : Int) ≤ i → i < j → frame x d i = x i

/-- At each level try both initial bits, keeping any prescribed p-bit suffix. -/
def fits (d : Nat) : Nat → Nat → Nat → Nat → Nat → Bool
  | 0, _, _, _, _ => true
  | n+1, a, b, p, w =>
    let tryBit := fun bit =>
      let z := extend d a b bit
      (p == 0 || w.testBit (p-1) == bit) &&
      (z.testBit d == bit) && fits d n z a (p-1) w
    tryBit false || tryBit true

theorem fits_of_return {p w n : Nat} (size : d < 2048) (a0 : Trace d x j a) (b0 : Trace d x (j+1) b)
    (h : Returns d x j n) (pins : HiddenTile.Strip x (j-↑p) p w) :
    fits d n a b p w = true := by
  induction n generalizing j a b p with
  | zero => rfl
  | succ n ih =>
    have lo : Trace d x (j-1+1) a := by simpa using a0
    have hi : Trace d x (j-1+2) b := by
      rwa [show j-1+2=j+1 by omega]
    have nx : Trace d x (j-1) (extend d a b (x (j-1))) :=
      fun t ht => (extend_bit size lo hi t (by omega)).symm
    have first : (extend d a b (x (j-1))).testBit d = x (j-1) := by
      rw [extend_bit size lo hi _ (by omega), h _ (by omega) (by omega)]
    have rest : Returns d x (j-1) n := fun i u v => h i (by omega) (by omega)
    have pins' : HiddenTile.Strip x (j-1-↑(p-1)) (p-1) w := by
      intro i hi
      rw [show j-1-↑(p-1)=j-↑p by omega]
      exact pins i (by omega)
    have ok : p = 0 ∨ w.testBit (p-1) = x (j-1) := by
      by_cases hp : p = 0
      · exact .inl hp
      right
      rw [← pins _ (by omega), show j-↑p+↑(p-1) = j-1 by omega]
    have tail := ih nx lo rest pins'
    have bit : ((p == 0 || w.testBit (p-1) == x (j-1)) &&
          ((extend d a b (x (j-1))).testBit d == x (j-1)) &&
          fits d n (extend d a b (x (j-1))) a (p-1) w) = true := by
      simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq]
      exact ⟨⟨ok,first⟩,tail⟩
    rw [fits, Bool.or_eq_true]
    cases e : x (j-1)
    · left; rwa [e] at bit
    · right; rwa [e] at bit


/-- Every successful path supplies a real initial strip independent of
the rows farther east, provided the prescribed incoming trace is present. -/
theorem realize {p w n : Nat} (size : d < 2048)
    (a0 : Trace d x j a) (b0 : Trace d x (j+1) b)
    (hw : p ≤ n) (h : fits d n a b p w = true) :
    ∃ y : Row, (∀ i ≥ j, y i = x i) ∧ Returns d y j n ∧
      HiddenTile.Strip y (j-↑p) p w := by
  induction n generalizing j a b p x with
  | zero =>
    exact ⟨x, fun _ _ => rfl, fun i lo hi => by omega, fun i lo => by omega⟩
  | succ n ih =>
    let Good := fun bit =>
      (p = 0 ∨ w.testBit (p-1) = bit) ∧
      (extend d a b bit).testBit d = bit ∧
      fits d n (extend d a b bit) a (p-1) w = true
    obtain ⟨bit,ok,yes,rest⟩ : ∃ bit, Good bit := by
      simp only [fits, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at h
      rcases h with h | h
      · exact ⟨false,h.1.1,h.1.2,h.2⟩
      · exact ⟨true,h.1.1,h.1.2,h.2⟩
    let z : Row := fun i => if i = j-1 then bit else x i
    have bit0 : z (j-1) = bit := by simp [z]
    have zz : ∀ i ≥ j, z i = x i := fun i hi => if_neg (by omega)
    have lo : Trace d z (j-1+1) a := by
      intro t ht
      rw [show j-1+1=j by omega, Ruler.same zz _ _ (by omega), a0 t ht]
    have hi : Trace d z (j-1+2) b := by
      intro t ht
      rw [show j-1+2=j+1 by omega, Ruler.same zz _ _ (by omega), b0 t ht]
    have next : Trace d z (j-1) (extend d a b bit) := by
      rw [← bit0]
      exact fun t ht => (extend_bit size lo hi t (by omega)).symm
    obtain ⟨y,above,returns,pin⟩ := ih next lo (by omega) rest
    refine ⟨y, fun i h => (above i (by omega)).trans (zz i h), ?_, ?_⟩
    · intro i l u
      by_cases eq : i = j-1
      · subst i
        rw [Ruler.same above _ _ (by omega), above _ (by omega),
          ← extend_bit size lo hi d (by omega), bit0, yes]
      exact returns i (by omega) (by omega)
    · intro i hi
      by_cases e : i = p-1
      · rw [e,show j-↑p+↑(p-1)=j-1 by omega,above _ (by omega),bit0]
        exact (ok.resolve_left (by omega)).symm
      rw [show j-↑p=j-1-↑(p-1) by omega]
      exact pin i (by omega)

def Waiting (d : Nat) (x : Row) (j : Int) :=
  ∀ t < d, HiddenTile.Strip (frame x t) j 2 (ForwardLoom.Weave.pair (17+t))

def Matches (d a b : Nat) :=
  ∀ i : Fin d, (ForwardLoom.Weave.pair (17+i.val)).testBit 0 = a.testBit i.val ∧
    (ForwardLoom.Weave.pair (17+i.val)).testBit 1 = b.testBit i.val

theorem traces (h : Waiting d x j) (m : Matches d a b) :
    Trace d x j a ∧ Trace d x (j+1) b := by
  constructor
  · intro i hi
    simpa using (h i hi 0 (by decide)).trans (m ⟨i,hi⟩).1
  · intro i hi
    simpa using (h i hi 1 (by decide)).trans (m ⟨i,hi⟩).2

/-- Exact number of additional rays that can return with this input. -/
def Limit (d p w extra : Nat) :=
  ∀ {x : Row} {j : Int}, Waiting d x j →
  (∃ y : Row, (∀ i ≥ j, y i = x i) ∧ Returns d y j (p+extra) ∧
    HiddenTile.Strip y (j-↑p) p w) ∧
  (HiddenTile.Strip x (j-↑p) p w → ¬Returns d x j (p+extra+1))

theorem tight {p w extra : Nat} (size : d < 2048) (m : Matches d a b)
    (ok : fits d (p+extra) a b p w = true ∧ fits d (p+extra+1) a b p w = false) :
    Limit d p w extra := by
  intro x j h
  obtain ⟨f,g⟩ := traces h m
  refine ⟨realize size f g (by omega) ok.1, ?_⟩
  intro pins ret
  have pass := fits_of_return size f g ret pins
  rw [ok.2] at pass
  contradiction


end Rule30.ClockPassage
