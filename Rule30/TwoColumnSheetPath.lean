import Rule30.TwoColumnSheetMachine

/-!
Partially specialize the table before laying out the jobs.
Labels in the free set retain all possible instructions, including
HALT. Both initial operands remain entirely free.
-/
namespace Rule30.Two.Column.Path.Sheet
open Reach
open Ray (Table Label State)
variable {m : Nat} {p : Table m} {s : State m} {h b i j d n t : Nat}

abbrev Mask (m : Nat) := Label m → Bool

def use (p : Table m) (free : Mask m) (a : Paths.Atom m) :=
  match a with
  | .entry q _ | .terminal q => free q || Pool.tableOnly p a
  | _ => true

def allow (p : Table m) (free : Mask m) (q : Label m) (w : Paths.Path m) :=
  (Paths.draft (Paths.beginAt q) w).all (use p free)

def jobs (p : Table m) (free : Mask m) (q : Label m) (b h : Nat) :=
  (batch q b h).filter (allow p free q)

def deck (p : Table m) (free : Mask m) (s : State m) (b h : Nat) :=
  (jobs p free s.pc b h).map (trial p s)

variable {free : Mask m}

theorem shared {p' : Table m} (l : ∀ q, free q=false → p q=p' q) (q : Label m) (b h : Nat) :
    jobs p free q b h=jobs p' free q b h := by
  have e : use p free=use p' free := by
    funext a
    cases a with
    | entry i k =>
      by_cases f : free i=false
      · simp [use,Pool.tableOnly,Paths.lookup,l i f]
      cases w : free i <;> simp [use,w] at f ⊢
    | terminal i =>
      by_cases f : free i=false
      · simp [use,Pool.tableOnly,l i f]
      cases w : free i <;> simp [use,w] at f ⊢
    | _ => rfl
  unfold jobs allow
  rw [e]

theorem retain (free : Mask m) {w : Paths.Path m} (a : (trial p s w).accept=true) :
    allow p free s.pc w=true := by
  rw [trial_ok,Paths.valid,Paths.check,Pool.split_tests,
    Bool.and_eq_true,Bool.and_eq_true] at a
  unfold allow
  apply List.all_eq_true.mpr
  intro t l
  have f := List.all_eq_true.mp a.1.1 t l
  cases t <;> simp [use,f]

theorem found (p : Table m) (free : Mask m) (g : covers s b) (h : Nat) :
    (∃ a∈deck p free s b h, a.accept=true) ↔ First.atStep p s h := by
  rw [←exists_iff p g]
  constructor
  · rintro ⟨a,t,v⟩
    obtain ⟨w,e,rfl⟩ := List.mem_map.mp t
    exact ⟨w,(List.mem_filter.mp e).1,v⟩
  rintro ⟨w,t,v⟩
  exact ⟨_,List.mem_map.mpr ⟨w,List.mem_filter.mpr ⟨t,retain free v⟩,rfl⟩,v⟩

theorem solve (g : covers s b) (v : ∀ h, First.atStep p s h → h<d) (free : Mask m) :
    matchesAt p s (deck p free s b) d := by
  intro h
  rw [found p free g]
  exact ⟨And.right,fun f => ⟨v h f,f⟩⟩

theorem six (g : covers s b) (v : m+1≤6) (p : Table m) (free : Mask m) :
    matchesAt p s (deck p free s b) (Transfer.cutoff m b) :=
  solve g (Transfer.complete_six s.pc b v p s rfl g) free

theorem pair (g : covers s b) (v : Transfer.pair p) (free : Mask m) :
    matchesAt p s (deck p free s b) (Height.deadline m (b*2+25)) :=
  solve g (fun _ u => Transfer.limit u g v) free

end Rule30.Two.Column.Path.Sheet
