import Rule30.TwoReachPoolCompact

/-!
First-HALT clauses. Exclude waits and require the proposed endpoint
to admit a HALT instruction consistent with its earlier edge checks.
This is a row-local syntax check. The actual table's terminal bit
remains an explicit query in every surviving clause.
-/
namespace Rule30.Two.Reach.First
open Ray (Label Table State)
open Paths (Edge Path Atom history valid beginAt)
open Pool (pool)
variable {m h k : Nat} {q : Label m} {w : Path m}

def moving (e : Edge m) := decide (e.1≠.wait)
def active (w : Path m) := w.all moving

def eligible (q : Label m) (w : Path m) :=
  active w && Pool.possibleRows (Paths.draft (beginAt q) w)

def batch (q : Label m) (h : Nat) := (pool q h).filter (eligible q)
def through (q : Label m) : Nat → List (Path m)
  | 0 => batch q 0
  | h+1 => through q h ++ batch q (h+1)

def atStep (p : Table m) (s : State m) (h : Nat) :=
  stopped p (iterateSource (step p) s h) ∧
    ∀ k, k<h → ¬stopped p (iterateSource (step p) s k)

def verdict (p : Table m) (s : State m) (w : Path m) := active w && valid p s w

theorem moving_iff (p : Table m) (s : State m) :
    moving (Paths.chosen p s)=true ↔ ¬stopped p s := by
  unfold moving Paths.chosen stopped
  cases p s.pc <;> simp <;> split <;> simp

theorem active_iff (p : Table m) (s : State m) (h : Nat) :
    active (history p s h)=true ↔ ∀ i, i<h → ¬stopped p (iterateSource (step p) s i) := by
  induction h generalizing s with
  | zero => simp [active,history]
  | succ h ih =>
    rw [history,active,List.all_cons,Bool.and_eq_true,moving_iff,← active,ih]
    constructor
    · rintro ⟨g,f⟩ (_|i) l
      · exact g
      exact f i (by omega)
    exact fun g => ⟨g 0 (by omega),fun i f => g (i+1) (by omega)⟩

theorem verdict_iff (p : Table m) (s : State m) (w : Path m) :
    verdict p s w=true ↔ w=history p s w.length ∧ atStep p s w.length := by
  rw [verdict,Bool.and_eq_true,Paths.accepts p s ((Paths.member w.length w).mpr rfl)]
  constructor
  · rintro ⟨u,e,g⟩
    exact ⟨e,g,(active_iff p s _).mp (by rw [← e];exact u)⟩
  rintro ⟨e,g,f⟩
  have u := (active_iff p s _).mpr f
  exact ⟨by rwa [← e] at u,e,g⟩

theorem unique (p : Table m) (s : State m) (a b : Path m)
    (u : verdict p s a=true) (v : verdict p s b=true) : a=b := by
  obtain ⟨e,f,g⟩ := (verdict_iff _ _ _).mp u
  obtain ⟨i,j,k⟩ := (verdict_iff _ _ _).mp v
  have l : a.length=b.length := by
    rcases Nat.lt_trichotomy a.length b.length with lt|eq|gt
    · exact False.elim (k _ lt f)
    · exact eq
    exact False.elim (g _ gt j)
  exact e.trans ((congrArg (history p s) l).trans i.symm)

theorem member (u : w ∈ batch q h) : w.length=h ∧ w∈pool q h ∧ active w=true := by
  obtain ⟨g,f⟩ := List.mem_filter.mp u
  exact ⟨(Pool.sound g).1,g,(Bool.and_eq_true _ _).mp f |>.1⟩

theorem complete (p : Table m) (s : State m) (u : atStep p s h) :
    history p s h ∈ batch s.pc h ∧ verdict p s (history p s h)=true := by
  have f := (active_iff p s h).mpr u.2
  have g := (Paths.accepts p s ((Paths.member _ _).mpr
      (Paths.history_length p s h))).mpr ⟨rfl,u.1⟩
  refine ⟨List.mem_filter.mpr ⟨Pool.member_history p s h,?_⟩,
    Bool.and_eq_true _ _ |>.mpr ⟨f,g⟩⟩
  rw [eligible,f,Bool.true_and,Pool.possibleRows_iff]
  rw [Paths.valid,Paths.check,Pool.split_tests,Bool.and_eq_true,Bool.and_eq_true] at g
  exact ⟨p,g.1.1⟩

theorem witness (u : w ∈ batch q h) :
    ∃ (p : Table m) (x y : Nat), verdict p ⟨q,x,y⟩ w=true := by
  obtain ⟨l,g⟩ := List.mem_filter.mp u
  rw [eligible,Bool.and_eq_true,Pool.possibleRows_iff] at g
  obtain ⟨f,p,v⟩ := g
  obtain ⟨r,x,y,t⟩ := (Pool.feasible_iff _ _).mp (Pool.sound l).2
  rw [Pool.split_tests,Bool.and_eq_true,Bool.and_eq_true] at t
  rw [Pool.draft,List.all_append,Bool.and_eq_true,List.all_cons] at v
  refine ⟨p,x,y,?_⟩
  simp only [verdict,f,Bool.true_and,Paths.valid,Paths.check,Pool.draft,
    List.all_append,List.all_cons,List.all_nil,Pool.split_tests,v.1,t.1.2,t.2]
  exact v.2

theorem batch_eval (p : Table m) (s : State m) (h : Nat) :
    (batch s.pc h).any (verdict p s)=true ↔ atStep p s h := by
  rw [List.any_eq_true]
  constructor
  · rintro ⟨w,g,v⟩
    exact (member g).1 ▸ ((verdict_iff _ _ _).mp v).2
  intro u
  exact ⟨_,complete p s u⟩

end Rule30.Two.Reach.First
