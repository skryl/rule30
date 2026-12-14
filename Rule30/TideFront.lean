import Rule30.TidePlate

/-!
The boundary is the least disagreement with the periodic substrate.
It can travel west by at most one site. Its eastward motion by more
than one shortens the stored word. Three local comparisons decide this
event for every payload, including words outside the encoding.
-/
namespace Rule30.Tide

structure Cut (x : Row) (t : Nat) (i : Int) : Prop where
  before : ∀ k, k<i → x k=substrate t k
  different : x i ≠ substrate t i

variable {x y : Row} {t : Nat} {i j : Int}

theorem Cut.unique (h : Cut x t i) (g : Cut x t j) : i=j := by
  by_cases a : i<j
  · exact (h.different (g.before i a)).elim
  by_cases b : j<i
  · exact (g.different (h.before j b)).elim
  omega

theorem Cut.first (h : Cut x t i) : x i= !substrate t i := by
  have d := h.different
  cases v : x i <;> cases w : substrate t i <;> simp_all

theorem Cut.ahead (h : Cut x t i) (k : Int) (a : k<i-1) :
    step x k=substrate (t+1) k := by
  rw [←shift,step,step,h.before _ (by omega),h.before _ (by omega),
    h.before _ (by omega)]

theorem Cut.speed (h : Cut x t i) (g : Cut (step x) (t+1) j) :
    i-1≤j := by
  by_cases a : j<i-1
  · exact (g.different (h.ahead _ a)).elim
  omega

def short (x : Row) (t : Nat) (i : Int) :=
  (step x (i-1)==substrate (t+1) (i-1)) &&
  (step x i==substrate (t+1) i) &&
  (step x (i+1)==substrate (t+1) (i+1))

theorem Cut.shortened (h : Cut x t i) (g : Cut (step x) (t+1) j) :
    short x t i=true ↔ i+1<j := by
  simp only [short,Bool.and_eq_true,beq_iff_eq]
  constructor
  · rintro ⟨⟨a,b⟩,c⟩
    have u := h.speed g
    have d := g.different
    have l : j≠i-1 := by rintro rfl; contradiction
    have m : j≠i := by rintro rfl; contradiction
    have n : j≠i+1 := by rintro rfl; contradiction
    omega
  intro a
  exact ⟨⟨g.before _ (by omega),g.before _ (by omega)⟩,g.before _ a⟩

private theorem logic (m l a b c v w : Bool) :
    localRule m l (!a)=localRule m l a →
    localRule l (!a) v=localRule l a b →
    localRule (!a) v w=localRule a b c →
    v=a ∧ l=true ∧
    (a=true ∧ b=false ∧ c=false ∨ a=false ∧ b=true ∧ w=false) := by
  cases m <;> cases l <;> decide +revert +kernel

theorem Cut.gate (h : Cut x t i) (s : short x t i=true) :
    x (i+1)=substrate t i ∧ substrate t (i-1)=true ∧
      (substrate t i=true ∧ substrate t (i+1)=false ∧ substrate t (i+2)=false ∨
       substrate t i=false ∧ substrate t (i+1)=true ∧ x (i+2)=false) := by
  simp only [short,Bool.and_eq_true,beq_iff_eq,←shift t,step,
    show i+1-1=i by omega,show i+1+1=i+2 by omega,show i-1+1=i by omega,
    h.before (i-1) (by omega),h.before (i-1-1) (by omega),h.first] at s
  exact logic _ _ _ _ _ _ _ s.1.1 s.1.2 s.2

/-- Arbitrary changes to the suffix are permitted, provided the first
payload bit changes. This compares two valid rows at a single instant. -/
theorem Cut.sensitive (h : Cut x t i) (s : short x t i=true)
    (g : Cut y t i) (v : x (i+1) ≠ y (i+1)) : short y t i=false := by
  cases a : short y t i
  · rfl
  exact (v ((h.gate s).1.trans (g.gate a).1.symm)).elim

private theorem legal (m l a b v : Bool)
    (p : localRule m l (!a)=localRule m l a) :
    l=true ∧ (localRule l (!a) v≠localRule l a b → a=true ∨ b=false)
      ∧ (localRule l (!a) v=localRule l a b → a=true ∨ b=true) := by
  decide +revert +kernel

theorem Cut.spent (h : Cut x t i) (g : Cut (step x) (t+1) j) (e : i≤j) :
    3+cost (phase (t+1) j) ≤ 2*(j-i).toNat+cost (phase t i) := by
  have p := g.before (i-1) (by omega)
  simp only [←shift t,step,show i-1+1=i by omega,
    h.before (i-1) (by omega),h.before (i-1-1) (by omega),h.first] at p
  have f := legal _ _ _ (substrate t (i+1)) (x (i+1)) p
  simp only [substrate,back,forth,reduced] at f
  rw [show phase (t+1) j=(phase t i+41+10*(j-i).toNat)%42 by unfold phase; omega]
  apply charge _ (small _ _) _ f.1
  · intro m
    apply f.2.1
    have d := g.different
    rw [show j=i by omega,← shift t,step,step,h.before _ (by omega),h.first] at d
    simpa only [substrate,back,forth,reduced] using d
  intro m
  apply f.2.2
  have d := g.before i (by omega)
  rw [← shift t,step,step,h.before _ (by omega),h.first] at d
  simpa only [substrate,back,forth,reduced] using d

def timer (x : Row) (t : Nat) (i : Int) :=
  rank (phase t i) (x (i+1)) (x (i+2)) (x (i+3))

theorem limit (x : Row) (t : Nat) (i : Int) : timer x t i ≤ 38 :=
  runLimit ⟨_,small t i⟩ _ _ _

theorem Cut.lower (h : Cut x t i) (g : Cut (step x) (t+1) j) (b : j≤i+1) :
    timer (step x) (t+1) j < timer x t i := by
  have q := descent ⟨_,small t i⟩ (x (i+1)) (x (i+2)) (x (i+3)) (x (i+4)) (x (i+5))
  dsimp only at q
  have c : phase t (i-1-1)=(phase t i+22)%42 := by unfold phase; omega
  have x0 : step x (i-1) =
      localRule (ink (phase t i+22)) (ink (phase t i+32)) (!ink (phase t i)) := by
    rw [step,show i-1+1=i by omega,h.before _ (by omega),h.before _ (by omega),h.first]
    simp only [substrate,c,back,reduced]
  have x1 : step x i =
      localRule (ink (phase t i+32)) (!ink (phase t i)) (x (i+1)) := by
    rw [step,h.before _ (by omega),h.first]
    simp only [substrate,back,reduced]
  have x2 : step x (i+1) =
      localRule (!ink (phase t i)) (x (i+1)) (x (i+2)) := by
    rw [step,show i+1-1=i by omega,show i+1+1=i+2 by omega,h.first]
    rfl
  have x3 : step x (i+2) = localRule (x (i+1)) (x (i+2)) (x (i+3)) := by
    rw [step,show i+2-1=i+1 by omega,show i+2+1=i+3 by omega]
  have x4 : step x (i+3) = localRule (x (i+2)) (x (i+3)) (x (i+4)) := by
    rw [step,show i+3-1=i+2 by omega,show i+3+1=i+4 by omega]
  have x5 : step x (i+4) = localRule (x (i+3)) (x (i+4)) (x (i+5)) := by
    rw [step,show i+4-1=i+3 by omega,show i+4+1=i+5 by omega]
  rw [←x0,←x1,←x2,←x3,←x4,←x5] at q
  have ll := h.speed g
  have d := g.different
  unfold timer
  by_cases l : j=i-1
  · rw [l,west,show i-1+1=i by omega,show i-1+2=i+1 by omega,
      show i-1+3=i+2 by omega]
    apply q.1
    simpa only [l,substrate,west,reduced] using d
  have nonleft := g.before (i-1) (by omega)
  simp only [substrate,west,reduced] at nonleft
  by_cases m : j=i
  · rw [m,later]
    apply q.2.1 nonleft
    simpa only [m,substrate,later,reduced] using d
  have right := g.before i (by omega)
  have p : j=i+1 := by omega
  simp only [substrate,later,reduced] at right
  rw [p,east,show i+1+1=i+2 by omega,show i+1+2=i+3 by omega,show i+1+3=i+4 by omega]
  apply q.2.2 nonleft right
  simpa only [p,substrate,east,reduced] using d

end Rule30.Tide
