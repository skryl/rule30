import Rule30.TwoReachHighState
import Rule30.TwoReachPairProgram

/-!
Each class uses a constant number of bounds on one initial operand,
regardless of the threshold. The class zero clause treats 0 and T
alike. The carried bit alone distinguishes them at the update.
-/
namespace Rule30.Two.Reach.High
open Ray (State Table Label)
open Paths (Atom Place)
open Pulse.Five (Formula)

variable {m : Nat}

private def either {α : Type} (u v : Formula α) :=
  Formula.neg (.both (.neg u) (.neg v))

private theorem either_eval {α : Type} (r : α → Bool) (u v : Formula α) :
    Formula.eval r (either u v)=true ↔ Formula.eval r u=true ∨ Formula.eval r v=true := by
  simp [either,Formula.eval]

def clause (f : Nat → Formula (Atom m)) (t j : Nat) : Formula (Atom m) :=
  let eq := fun a => Formula.both (f a) (.neg (f (a+1)))
  if j=0 then either (eq 0) (eq t)
  else if j=1 then either (.both (eq 1) (.neg (f t))) (eq (t+1))
  else if j=2 then either (.both (f 2) (.neg (f (t-2)))) (f (t+2))
  else if j=3 then .both (f 2) (.both (f (t-1)) (.neg (f t)))
  else if j=4 then .both (f 2) (.both (f (t-2)) (.neg (f (t-1))))
  else .zero

theorem clause_iff (f : Nat → Formula (Atom m)) (r : Atom m → Bool) (t j n : Nat)
    (h : ∀ a, Formula.eval r (f a)=true ↔ a≤n) :
    Formula.eval r (clause f t j)=true ↔ bucket t n=j := by
  unfold clause
  dsimp only
  have e (a : Nat) : Formula.eval r (f a)=false ↔ ¬a≤n := by
    rw [←Bool.not_eq_true,h]
  have b : bucket t n=if t≤n then min (n-t) 2 else if n<2 then n else
      if n+1=t then 3 else if n+2=t then 4 else 2 := rfl
  split
  · simp only [either_eval,Formula.eval,Bool.and_eq_true,Bool.not_eq_true',h,e]
    rw [b];repeat' first | omega | split
  split
  · simp only [either_eval,Formula.eval,Bool.and_eq_true,Bool.not_eq_true',h,e]
    rw [b];repeat' first | omega | split
  split
  · simp only [either_eval,Formula.eval,Bool.and_eq_true,Bool.not_eq_true',h,e]
    rw [b];repeat' first | omega | split
  split
  · simp only [Formula.eval,Bool.and_eq_true,Bool.not_eq_true',h,e]
    rw [b];repeat' first | omega | split
  split
  · simp only [Formula.eval,Bool.and_eq_true,Bool.not_eq_true',h,e]
    rw [b];repeat' first | omega | split
  have u := small t n
  simp only [Formula.eval,Bool.false_eq_true,false_iff];omega

def category (t : Nat) (z : Place m) (j : Nat) : Formula (Atom m) :=
  if z.pc.val=j/25 then
    .both (clause (fun a => .atom (.first (z.dx+1-a) true)) t (j/5%5))
      (clause (fun a => .atom (.second (z.dy+1-a) true)) t (j%5))
  else .zero

theorem category_iff (p : Table m) {s : State m} {z : Place m} {x y : Nat}
    (a : Paths.Realizes z s x y) (t j : Nat) :
    Formula.eval (Paths.read p x y) (category t z j)=true ↔ tag t s=j := by
  obtain ⟨u,v,w⟩ := a
  have g := small t s.x
  have b := small t s.y
  rw [category,u]
  split
  · rw [Formula.eval,Bool.and_eq_true,clause_iff _ _ _ _ s.x,clause_iff _ _ _ _ s.y]
    · unfold tag;omega
    all_goals
      intro r
      simp [Formula.eval,Paths.read]
      omega
  simp only [Formula.eval,Bool.false_eq_true,false_iff]
  intro e
  have d : tag t s/25=s.pc.val := by unfold tag;omega
  rw [e] at d
  omega

def formula (t : Nat) (q : Label m) (i j : Nat) :=
  let a := Paths.beginAt q
  trim (someTrue (Local.midpoints a (2*i) 0 none) fun b =>
    .both (Local.go (Local.rounds (2*i)) (2*i) a (some b)) (category t b j))

theorem formula_iff (t : Nat) (p : Table m) (s : State m) (i j : Nat) :
    Formula.eval (Paths.read p s.x s.y) (formula t s.pc i j)=true ↔
    tag t (Pair.atStart p s i)=j := by
  have a : Paths.Realizes (Paths.beginAt s.pc) s s.x s.y := by
    simp [Paths.Realizes,Paths.beginAt]
  obtain ⟨z,h,d,g⟩ := Local.endpoint p a (Local.cover (2*i))
  unfold formula
  dsimp only
  rw [(trim_spec _ _).1,some_eval]
  constructor
  · rintro ⟨b,_,v⟩
    rw [Formula.eval,Bool.and_eq_true,g,Local.selected] at v
    obtain ⟨rfl,u⟩ := v
    exact (category_iff p h t j).mp u
  intro u
  refine ⟨z,Local.member d (by rfl),?_⟩
  rw [Formula.eval,Bool.and_eq_true,g,Local.selected]
  exact ⟨rfl,(category_iff p h t j).mpr u⟩

def pins (t : Nat) (q : Label m) (i j : Nat) :=
  Barrington.compile (formula t q i j) .a false

def query (t : Nat) (p : Table m) (s : State m) (i j : Nat) : Register.Test where
  device := Race.Station.load ((pins t s.pc i j).map (Barrington.read (Paths.read p s.x s.y)))
  bit := Formula.eval (Paths.read p s.x s.y) (formula t s.pc i j)
  controls := by
    intro r
    rw [(Race.Station.loaded _).2]
    have h := Barrington.correct (formula t s.pc i j) (Paths.read p s.x s.y) .a false r
    rw [Bool.xor_false] at h
    exact h

theorem query_iff (t : Nat) (p : Table m) (s : State m) (i j : Nat) :
    (query t p s i j).bit=true ↔ tag t (Pair.atStart p s i)=j :=
  formula_iff t p s i j

theorem query_cost (t : Nat) (p : Table m) (s : State m) (i j : Nat) :
    (query t p s i j).device.cost=3*(pins t s.pc i j).length := by
  simp only [query,(Race.Station.loaded _).1,List.length_map]

end Rule30.Two.Reach.High
