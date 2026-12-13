import Rule30.Plan.Pass

namespace Rule30.Plan.Target

/-! A sufficient local proof method for a candidate construction.
One width-r output window has three overlapping predecessor windows of
width r. A stronger invariant may be needed if these lose correlations. -/

abbrev Block (r : Nat) := Fin r → Bool

def sample (r : Nat) (x : Row) (i : Int) : Block r := fun a => x (i + a.val)

def sub {r : Nat} (v : Block (r+2)) (k : Fin 3) : Block r :=
  fun a => v ⟨a.val + k.val, by omega⟩

def evolve {r : Nat} (v : Block (r+2)) : Block r :=
  fun a => localRule (sub v 0 a) (sub v 1 a) (sub v 2 a)

theorem sub_sample (r : Nat) (x : Row) (i : Int) (k : Fin 3) :
    sub (sample (r+2) x (i-1)) k = sample r x (i-1+k.val) := by
  funext a
  simp only [sub, sample]
  congr 1
  omega

theorem evolve_sample (r : Nat) (x : Row) (i : Int) :
    evolve (sample (r+2) x (i-1)) = sample r (step x) i := by
  funext a
  simp only [evolve, sub, sample, step, Fin.val_zero, Fin.val_one]
  congr 2 <;> omega

def matchesAt (d : Detector) {r : Nat} (fits : d.pattern.length ≤ r) (v : Block r) :=
  ∀ a : Fin d.pattern.length, v ⟨a.val, by omega⟩ = d.pattern.get a

/-- Obligations on a family of windows. The n in the plan is s.cells.length.
Only the width r is fixed across all passes. -/
structure Windows (p : Target) (r : Nat) where
  det : Detector
  fits : det.pattern.length ≤ r
  ticks : Frame p → Nat
  positive : ∀ s, 0 < ticks s
  allow : Frame p → Nat → Int → Block r → Prop
  step : ∀ s t, t < ticks s → ∀ i (v : Block (r+2)),
    (∀ k : Fin 3, allow s t (i-1+k.val) (sub v k)) → allow s (t+1) i (evolve v)
  quiet : ∀ s, ¬ p.reports s → ∀ t, t < ticks s → ∀ v,
    allow s t det.start v → ¬ matchesAt det fits v
  hit : ∀ s, p.reports s → ∃ t ≤ ticks s, ∀ v,
    allow s t det.start v → matchesAt det fits v
  close : ∀ s, ¬ p.reports s → ∀ i v, allow s (ticks s) i v → allow (p.advance s) 0 i v

namespace Windows

variable {p : Target} {r : Nat} (a : p.Windows r)

def ready (s : Frame p) (x : Row) := ∀ i, a.allow s 0 i (sample r x i)

theorem holds {s : Frame p} {x : Row} (h : a.ready s x)
    (t : Nat) (ht : t ≤ a.ticks s) (i : Int) :
    a.allow s t i (sample r (run x t) i) := by
  induction t generalizing i with
  | zero => exact h i
  | succ t ih =>
    rw [run, ← evolve_sample]
    apply a.step _ _ ht
    intro k
    rw [sub_sample]
    exact ih (by omega) _

/-- Initialization and decoding are independent obligations. No closure
under arbitrary lengths is inferred from a finite search. -/
def toConstruction {Y : Type} (seed : Y → List Bool)
    (enc : Encoding) (read : List Bool → Option (Frame p))
    (init : ∀ y, a.ready (p.start (seed y)) (enc.row (seed y)))
    (complete : ∀ s x, a.ready s x → ∃ n, read (window x n) = some s)
    (sound : ∀ s x, a.ready s x → ∀ n v, read (window x n) = some v → v = s) :
    p.Construction seed where
  enc := enc
  det := a.det
  Rel := a.ready
  init := init
  read := read
  complete := complete
  sound := sound
  ticks := a.ticks
  positive := a.positive
  hit := by
    intro s x h hs
    obtain ⟨t, ht, marked⟩ := a.hit s hs
    exact ⟨t, ht, marked _ (a.holds h t ht _)⟩
  advance := by
    intro s x h hs
    constructor
    · exact fun i => a.close _ hs _ _ (a.holds h _ (Nat.le_refl _) i)
    · exact fun t ht => a.quiet _ hs _ ht _ (a.holds h _ (Nat.le_of_lt ht) _)

end Windows

end Rule30.Plan.Target
