import Rule30.TwoBarringtonStream
import Rule30.TwoBarringtonMachine

/-!
One fixed sequence of questions for every finite two-counter
table, every entry label and both unbounded operands. Only pin
values depend on the instance. The observation schedule and
wiring are common. The infinite left input is a signed-literal
expansion extending arbitrarily far left.
-/
namespace Rule30.Two.Barrington.Uniform
open Pulse.Five (Formula)
open Ray (Label Table State)
open Feedback.Five (detector)
open Feedback.Five.Serial (position)
variable {m : Nat}

inductive Atom
  | entry (n : Nat) (q : Label n)
  | input (n : Nat) (a : Paths.Atom n)

def values (p : Table m) (s : State m) : Atom → Bool
  | .entry n q => decide (n=m ∧ q.val=s.pc.val)
  | .input n a => if e : n=m then Paths.read p s.x s.y (e ▸ a) else false

def lift : Formula (Paths.Atom m) → Formula Atom
  | .atom a => .atom (.input m a)
  | .zero => .zero
  | .neg f => .neg (lift f)
  | .both f g => .both (lift f) (lift g)

theorem lifted (p : Table m) (s : State m) (f : Formula (Paths.Atom m)) :
    (lift f).eval (values p s)=f.eval (Paths.read p s.x s.y) := by
  induction f <;> simp_all [lift,Formula.eval,values]

def question (limit h : Nat) := Reach.someTrue (List.range (limit+1)) fun n =>
  Reach.someTrue (Paths.labels n) fun q =>
    .both (.atom (.entry n q)) (lift (Reach.formula q h))

theorem correct (p : Table m) (s : State m) (limit h : Nat) :
    (question limit h).eval (values p s)=true ↔ m≤limit ∧ Machine.accepts p s h := by
  rw [question,Reach.some_eval]
  constructor
  · rintro ⟨n,hn,a⟩
    rw [Reach.some_eval] at a
    obtain ⟨q,_,z⟩ := a
    rw [Formula.eval,Bool.and_eq_true,Formula.eval,values,decide_eq_true_eq] at z
    obtain ⟨⟨e,v⟩,r⟩ := z
    subst n
    have g : q=s.pc := Fin.ext v
    rw [g,lifted,Reach.correct] at r
    exact ⟨Nat.le_of_lt_succ (List.mem_range.mp hn),r⟩
  rintro ⟨le,a⟩
  refine ⟨m,List.mem_range.mpr (by omega),?_⟩
  rw [Reach.some_eval]
  refine ⟨s.pc,List.mem_ofFn.mpr ⟨_,rfl⟩,?_⟩
  rw [Formula.eval,Bool.and_eq_true,Formula.eval,values,decide_eq_true_eq,lifted,Reach.correct]
  exact ⟨⟨rfl,rfl⟩,a⟩

def family (h : Nat) := question h h
def row (p : Table m) (s : State m) := Stream.row family (values p s)
def tick := Stream.tick family
def place := Stream.place family

theorem sample (p : Table m) (s : State m) (h : Nat) :
    run (row p s) (tick h) (place h)=true ↔ m≤h ∧ Machine.accepts p s h := by
  rw [row,tick,place,Stream.sample,family,correct]

theorem halts (p : Table m) (s : State m) :
    Halts (step p) (stopped p) s ↔ ∃ h, run (row p s) (tick h) (place h)=true := by
  constructor
  · rintro ⟨n,a⟩
    exact ⟨m+n,(sample p s _).mpr ⟨by omega,n,by omega,a⟩⟩
  rintro ⟨h,a⟩
  obtain ⟨_,n,_,b⟩ := (sample p s h).mp a
  exact ⟨n,b⟩

theorem stable (p : Table m) (s : State m) :
    Halts (step p) (stopped p) s ↔
      ∃ n, ∀ h, n≤h → run (row p s) (tick h) (place h)=true := by
  constructor
  · rintro ⟨n,a⟩
    exact ⟨m+n,fun h e => (sample p s _).mpr ⟨by omega,n,by omega,a⟩⟩
  rintro ⟨n,h⟩
  exact (halts p s).mpr ⟨n,h n (by omega)⟩

theorem stationary (p : Table m) (s : State m) (limit h t : Nat) :
    detector.fires (run (Literal.install (question limit h) (values p s) true) t) ↔
      t=Feedback.Five.date (position (count (question limit h))) ∧
      m≤limit ∧ Machine.accepts p s h := by
  rw [Literal.pulse,correct]

end Rule30.Two.Barrington.Uniform
