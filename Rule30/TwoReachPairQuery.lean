import Rule30.TwoReachPairState
import Rule30.TwoReachLocal

/-!
A live label and two coarse comparisons at the start of a pair.
All possible displacements and labels enter the syntax. Each actual
test pin reads one table entry or a threshold on one initial input.
-/
namespace Rule30.Two.Reach.Pair
open Ray (State Table Label)
open Paths (Atom Place)
open Pulse.Five (Formula)
open Register (Test)

variable {m : Nat}

def category (z : Place m) (k : Nat) : Formula (Atom m) :=
  if z.pc.val=k/4 then
    .both (.atom (.first (z.dx-1) (decide (k%2=1))))
      (.atom (.second (z.dy-1) (decide (k/2%2=1))))
  else .zero

theorem category_iff (p : Table m) {s : State m} {z : Place m} {x y : Nat}
    (a : Paths.Realizes z s x y) (k : Nat) :
    Formula.eval (Paths.read p x y) (category z k)=true ↔ tag s=k := by
  obtain ⟨u,v,w⟩ := a
  unfold category
  rw [u]
  split
  · simp only [Formula.eval,Paths.read,Bool.and_eq_true,beq_iff_eq,decide_eq_decide]
    unfold tag bit
    split <;> split <;> omega
  simp only [Formula.eval,Bool.false_eq_true,false_iff]
  intro e
  have d : tag s/4=s.pc.val := by unfold tag bit;split <;> split <;> omega
  rw [e] at d
  omega

def formula (q : Label m) (i k : Nat) :=
  let a := Paths.beginAt q
  trim (someTrue (Local.midpoints a (2*i) 0 none) fun b =>
    .both (Local.go (Local.rounds (2*i)) (2*i) a (some b)) (category b k))

theorem formula_iff (p : Table m) (s : State m) (i k : Nat) :
    Formula.eval (Paths.read p s.x s.y) (formula s.pc i k)=true ↔
    tag (source p s (2*i))=k := by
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
    exact (category_iff p h k).mp u
  intro u
  refine ⟨z,Local.member d (by rfl),?_⟩
  rw [Formula.eval,Bool.and_eq_true,g,Local.selected]
  exact ⟨rfl,(category_iff p h k).mpr u⟩

def pins (q : Label m) (i k : Nat) :=
  Barrington.compile (formula q i k) .a false

def query (p : Table m) (s : State m) (i k : Nat) : Test where
  device := Race.Station.load ((pins s.pc i k).map (Barrington.read (Paths.read p s.x s.y)))
  bit := Formula.eval (Paths.read p s.x s.y) (formula s.pc i k)
  controls := by
    intro t
    rw [(Race.Station.loaded _).2]
    have h := Barrington.correct (formula s.pc i k) (Paths.read p s.x s.y) .a false t
    rw [Bool.xor_false] at h
    exact h

theorem query_iff (p : Table m) (s : State m) (i k : Nat) :
    (query p s i k).bit=true ↔ tag (source p s (2*i))=k :=
  formula_iff p s i k

theorem query_cost (p : Table m) (s : State m) (i k : Nat) :
    (query p s i k).device.cost=3*(pins s.pc i k).length := by
  simp only [query,(Race.Station.loaded _).1,List.length_map]

end Rule30.Two.Reach.Pair
