import Rule30.DiagonalBlocks

/-!
If two distinct control states perform different symbol permutations,
a pair of such states cannot relay a free carry indefinitely through
a fixed output word. For binary conditional toggles the whole next
state must be a function of the new data bit alone.
-/
namespace Rule30.Diagonal.Sections.Blocks

variable {Q D : Type} {g : Blocks Q D}

/-- Assume the state can be distinguished by its action on one symbol. -/
def Distinct (g : Blocks Q D) :=
  ∀ q r, (∀ d, g.prior q d=g.prior r d) → q=r

/-- With two symbols, bijectivity leaves only a hold and a toggle. -/
theorem binary {g : Blocks Q Bool} (ok : g.Realizes) (q : Q) (d : Bool) :
    g.prior q d = (d ^^ g.prior q false) := by
  cases d
  · simp
  have ne : g.prior q true ≠ g.prior q false :=
    fun h => Bool.false_ne_true (g.injective ok q _ _ h).symm
  cases a : g.prior q true <;> cases b : g.prior q false <;> simp_all

theorem synchronize (ok : g.Realizes) (obs : g.Distinct)
    (q r : Q) (w : List D) (far : g.passes≤g.width*w.length) :
    g.advance q w = g.advance r w :=
  obs _ _ fun d => g.forget ok q r w d far

theorem reset (g : Blocks Bool D) (ok : g.Realizes) (obs : g.Distinct)
    (d : D) : g.emit false d = g.emit true d := by
  apply Classical.byContradiction
  intro ne
  have inj (q r : Bool) (e : g.emit q d=g.emit r d) : q=r := by
    cases q <;> cases r
    · rfl
    · exact False.elim (ne e)
    · exact False.elim (ne e.symm)
    · rfl
  have iter (n : Nat) (q r : Bool)
      (e : g.advance q (List.replicate n d)=g.advance r (List.replicate n d)) : q=r := by
    induction n generalizing q r with
    | zero => exact e
    | succ n ih =>
      rw [List.replicate_succ,advance,advance] at e
      exact inj _ _ (ih _ _ e)
  have enough : g.passes ≤ g.width * (List.replicate g.passes d).length := by
    rw [List.length_replicate]
    simpa using Nat.mul_le_mul_right g.passes g.positive
  exact Bool.false_ne_true (iter _ _ _ (synchronize ok obs false true _ enough))

/-- When a binary command affects the data, the next command can only
be a function of the resulting data bit. -/
theorem classify_binary {g : Blocks Bool Bool} (ok : g.Realizes) :
    (∃ b, ∀ q d, g.prior q d = (d ^^ b)) ∨
    (∃ b, ∀ q d, g.prior q d = ((d ^^ q) ^^ b) ∧ g.emit q d = g.emit false d) := by
  by_cases eq : g.prior false false = g.prior true false
  · left
    refine ⟨g.prior false false,?_⟩
    intro q d
    rw [binary ok]
    cases q
    · rfl
    · rw [eq]
  right
  have obs : g.Distinct := by
    intro q r h
    cases q <;> cases r
    · rfl
    · exact False.elim (eq (h false))
    · exact False.elim (eq (h false).symm)
    · rfl
  refine ⟨g.prior false false,?_⟩
  intro q d
  constructor
  · rw [binary ok]
    cases q <;> cases d <;> cases a : g.prior false false <;>
      cases b : g.prior true false <;> simp_all
  cases q
  · rfl
  · exact (g.reset ok obs _).symm

/-- The inverse form of "new bit = old bit XOR control". -/
def Toggle (g : Blocks Bool Bool) := ∀ q d, g.prior q d = (d ^^ q)

theorem toggles {g : Blocks Bool Bool} (t : g.Toggle) : g.Distinct := by
  intro q r h
  simpa [t q false,t r false] using h false

def signal (g : Blocks Bool Bool) (q x : Bool) := g.emit q (x ^^ q)

theorem factors {g : Blocks Bool Bool} (ok : g.Realizes) (t : g.Toggle) :
    ∃ f : Bool → Bool, ∀ q x, g.signal q x=f (x ^^ q) := by
  refine ⟨g.emit false,?_⟩
  intro q x
  cases q
  · rfl
  · exact (g.reset ok (toggles t) _).symm

theorem alternatives {g : Blocks Bool Bool} (ok : g.Realizes) (t : g.Toggle) :
    (∃ b, ∀ q x, g.signal q x=b) ∨
    (∃ b, ∀ q x, g.signal q x=((x ^^ q) ^^ b)) := by
  obtain ⟨f,eq⟩ := factors ok t
  by_cases same : f false=f true
  · left
    refine ⟨f false,?_⟩
    intro q x
    rw [eq]
    cases x ^^ q
    · rfl
    · exact same.symm
  right
  refine ⟨f false,?_⟩
  intro q x
  rw [eq]
  cases x ^^ q
  · simp
  · cases a : f false <;> cases b : f true <;> simp_all

theorem no_carry {g : Blocks Bool Bool} (t : g.Toggle)
    (h : ∀ q x, g.signal q x=(q && x)) : ¬g.Realizes := by
  intro ok
  obtain ⟨f,eq⟩ := factors ok t
  have e : g.signal false false=g.signal true true := by rw [eq,eq];rfl
  rw [h,h] at e
  contradiction

theorem no_borrow {g : Blocks Bool Bool} (t : g.Toggle)
    (h : ∀ q x, g.signal q x=(q && !x)) : ¬g.Realizes := by
  intro ok
  obtain ⟨f,eq⟩ := factors ok t
  have e : g.signal false true=g.signal true false := by rw [eq,eq];rfl
  rw [h,h] at e
  contradiction

end Rule30.Diagonal.Sections.Blocks
