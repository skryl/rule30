import Rule30.TwoReachTrim
import Rule30.TwoReachFirstCount
import Rule30.TwoReachUniqueGates
import Rule30.TwoBarrington

/-!
A write-once packet at clause boundaries. A false candidate leaves
all five states unchanged. The sole successful first-HALT candidate
turns the packet exactly once over the entire infinite sequence.
There is no reload or inverse script between successive answers.
-/
namespace Rule30.Two.Reach.First
open Ray (Label Table State)
open Paths (Path Atom)
open Unique (Piece Implements boundedBy choose)
open Pulse.Five (Formula)
open Barrington (Cycle Script rank runPins)
variable {m : Nat} {q : Label m} {w : Path m}

/-- Do not allocate a pin for constant-true padding. -/
def checks (q : Label m) (w : Path m) :=
  (Pool.clause true q w).filter fun a => decide (a≠.one)

def term (q : Label m) (w : Path m) : Formula (Atom m) :=
  trim (.neg (someTrue (checks q w) fun a => .neg (.atom a)))

def contribution (q : Label m) (w : Path m) : Piece (Atom m) := fun cycle =>
  if active w then Barrington.compile (term q w) cycle false else []

def script (q : Label m) (ws : List (Path m)) := choose ws (contribution q)
def pins (q : Label m) (h : Nat) := script q (through q h) .a

theorem term_ok (p : Table m) (s : State m) (w : Path m) :
    (term s.pc w).eval (Paths.read p s.x s.y)=Paths.valid p s w := by
  rw [term,(trim_spec _ _).1,← Pool.clause_ok true,Bool.eq_iff_iff,Formula.eval,
    Bool.not_eq_true',Bool.eq_false_iff,Ne,some_eval,List.all_eq_true]
  constructor
  · intro g a e
    by_cases u : a=.one
    · subst a;rfl
    by_cases v : Paths.read p s.x s.y a=true
    · exact v
    exact False.elim (g ⟨a,List.mem_filter.mpr ⟨e,decide_eq_true u⟩,by simp [Formula.eval,v]⟩)
  intro g
  rintro ⟨a,e,f⟩
  simp [Formula.eval,g _ (List.mem_filter.mp e).1] at f

theorem contributes (p : Table m) (s : State m) (w : Path m) :
    Implements (Paths.read p s.x s.y) (contribution s.pc w) (verdict p s w) := by
  intro cycle z
  rw [contribution,verdict]
  cases e : active w
  · rfl
  rw [if_pos rfl,Barrington.correct,Bool.xor_false,term_ok,Bool.true_and]

theorem script_ok (p : Table m) (s : State m) {ws : List (Path m)} (d : ws.Nodup) :
    Implements (Paths.read p s.x s.y) (script s.pc ws) (ws.any (verdict p s)) :=
  Unique.choose_ok d (contributes p s) (unique p s)

theorem stage (p : Table m) (s : State m) (h : Nat) (z : Feedback.Five.State) :
    runPins (Paths.read p s.x s.y) (script s.pc (batch s.pc h) .a) z=
      Cycle.a.effect ((batch s.pc h).any (verdict p s)) z :=
  script_ok p s (List.Pairwise.filter _ (Pool.distinct _ _)) _ _

theorem sample (p : Table m) (s : State m) (h : Nat) :
    runPins (Paths.read p s.x s.y) (pins s.pc h) 4=
      if (through s.pc h).any (verdict p s) then 0 else 4 := by
  rw [pins,script_ok p s (through_distinct _ _)]
  cases (through s.pc h).any (verdict p s) <;> rfl

theorem script_append (q : Label m) (u v : List (Path m)) (cycle : Cycle) :
    script q (u++v) cycle=script q u cycle++script q v cycle :=
  List.flatMap_append

theorem absorbing (p : Table m) (s : State m) (u v : List (Path m))
    (d : (u++v).Nodup) (e : u.any (verdict p s)=true) :
    ∀ z, runPins (Paths.read p s.x s.y) (script s.pc v .a) z=z := by
  have f : v.any (verdict p s)=false := by
    obtain ⟨a,r,g⟩ := List.any_eq_true.mp e
    rw [List.any_eq_false]
    intro b l k
    exact (List.pairwise_append.mp d).2.2 a r b l (unique p s a b g k)
  intro z
  rw [script_ok p s (List.pairwise_append.mp d).2.1,f];rfl

def unit (m : Nat) := 13*4^((2*(m+1)+5).log2+1)

private theorem log_mono {i j : Nat} (l : i≤j) : i.log2≤j.log2 := by
  by_cases e : i=0
  · simp [e]
  have z := (Nat.log2_lt e).mpr (Nat.lt_of_le_of_lt l Nat.lt_log2_self)
  omega

theorem contribution_size {h : Nat} (u : w∈Pool.pool q h) :
    boundedBy (contribution q w) (unit m) := by
  have l : (checks q w).length≤2*(m+1)+5 := by
    refine Nat.le_trans (List.length_filter_le _ _) ?_
    rw [Pool.clause_size true u]
    exact Nat.le_refl _
  have g : rank (term q w)≤(2*(m+1)+5).log2+1 := by
    unfold term
    refine Nat.le_trans (trim_spec (fun _ => false) _).2.2 ?_
    rw [rank]
    exact Nat.le_trans (some_rank _ _ 0 (fun _ => Nat.le_refl _))
      (by have := log_mono l;omega)
  intro cycle
  rw [contribution]
  split
  · have b := Barrington.cost (term q w) cycle false
    exact Nat.le_trans (by omega : _≤13*4^rank (term q w))
      (Nat.mul_le_mul_left 13 (Nat.pow_le_pow_right (by decide) g))
  exact Nat.zero_le _

theorem script_size (q : Label m) (ws : List (Path m))
    (u : ∀ w∈ws, ∃ h, w∈Pool.pool q h) (cycle : Cycle) :
    (script q ws cycle).length≤ws.length*unit m := by
  induction ws with
  | nil => simp [script,choose]
  | cons w ws ih =>
    obtain ⟨_,v⟩ := u w List.mem_cons_self
    have f := ih (fun a e => u a (List.mem_cons_of_mem _ e))
    have g := contribution_size v cycle
    rw [show script q (w::ws) cycle=contribution q w cycle++script q ws cycle by rfl,
      List.length_append,List.length_cons,Nat.succ_mul]
    omega

theorem size (q : Label m) (h : Nat) : (pins q h).length≤Pool.cap m h*unit m := by
  refine Nat.le_trans (script_size _ _ ?_ _) (Nat.mul_le_mul_right _ (quadratic _ _))
  intro a e
  obtain ⟨i,_,g⟩ := through_mem.mp e
  exact ⟨i,(member g).2.1⟩

end Rule30.Two.Reach.First
