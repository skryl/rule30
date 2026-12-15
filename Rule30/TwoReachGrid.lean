import Rule30.TwoReachOr
import Rule30.DoubleLiveRoutePathsList

/-!
A vertex consists of a program label and two signed displacements
from the original unknown operands. It belongs to a square of side
2H+1. At most two literals are needed to certify a proposed edge,
one program flag and one threshold of a single operand.
-/
namespace Rule30.Two.Reach
open Pulse.Five
open Ray (Label Table State)
open Paths (Atom Place Move read)

def volume (m h : Nat) := (m+1)*((2*h+1)*(2*h+1))

def vertices (m h : Nat) : List (Place m) :=
  (Paths.labels m).flatMap fun q =>
    (List.range (2*h+1)).flatMap fun (i:Nat) =>
      (List.range (2*h+1)).map fun (j:Nat) => ⟨q,(i:Int)-h,(j:Int)-h⟩

private theorem length_of_flat {α β : Type} (u : List α) (f : α → List β) (k : Nat)
    (h : ∀ i, (f i).length=k) : (u.flatMap f).length=u.length*k := by
  induction u with
  | nil => simp
  | cons i u ih =>
    rw [List.flatMap_cons,List.length_append,h,ih,List.length_cons,Nat.succ_mul];omega

theorem count (m h : Nat) : (vertices m h).length=volume m h := by
  rw [vertices,length_of_flat _ _ ((2*h+1)*(2*h+1)),Paths.labels,List.length_ofFn,volume]
  intro q
  rw [length_of_flat _ _ (2*h+1) (by simp),List.length_range]

variable {m h x y t : Nat} {a b : Place m} {s : State m}

def Inside (a : Place m) (t : Nat) :=
  -(t:Int)≤a.dx ∧ a.dx≤t ∧ -(t:Int)≤a.dy ∧ a.dy≤t

theorem Inside.member (g : Inside a t) (l : t≤h) : a ∈ vertices m h := by
  unfold Inside at g
  rw [vertices,List.mem_flatMap]
  refine ⟨a.pc,List.mem_ofFn.mpr ⟨_,rfl⟩,List.mem_flatMap.mpr
    ⟨(a.dx+h).toNat,List.mem_range.mpr (by omega),List.mem_map.mpr
      ⟨(a.dy+h).toNat,List.mem_range.mpr (by omega),?_⟩⟩⟩
  simp only [show (↑(a.dx+h).toNat:Int)-h=a.dx by omega,
    show (↑(a.dy+h).toNat:Int)-h=a.dy by omega]

theorem Inside.move (g : Inside a t) (e : Paths.Edge m) :
    Inside (Paths.shift a e) (t+1) := by
  unfold Inside at *
  rcases e with ⟨d,q⟩
  cases d <;> simp [Paths.shift] <;> omega

def arc (a b : Place m) (d : Move) : Formula (Atom m) :=
  let e := (d,b.pc)
  if Paths.shift a e=b then .both (.atom (.entry a.pc e)) (.atom (Paths.flag a d))
  else .zero

def adjacent (a b : Place m) := someTrue Paths.moves (arc a b)

theorem adjacent_eval (p : Table m) (g : Paths.Realizes a s x y) (b : Place m) :
    Formula.eval (read p x y) (adjacent a b)=true ↔ Paths.shift a (Paths.chosen p s)=b := by
  rw [adjacent,some_eval]
  have test (d : Move) : Formula.eval (read p x y) (arc a b d)=true ↔
      Paths.shift a (d,b.pc)=b ∧ (d,b.pc)=Paths.chosen p s := by
    by_cases u : Paths.shift a (d,b.pc)=b
    · simp only [arc,if_pos u,Formula.eval,Bool.and_eq_true,u,if_true,true_and]
      exact g.valid p (d,b.pc)
    simp [arc,u,Formula.eval]
  constructor
  · rintro ⟨d,_,f⟩
    obtain ⟨l,e⟩ := (test d).mp f
    rw [← e,l]
  intro e
  let d := (Paths.chosen p s).1
  have r : (d,b.pc)=Paths.chosen p s := by
    apply Prod.ext
    · rfl
    exact (congrArg Place.pc e).symm
  refine ⟨d,by cases d <;> decide,(test d).mpr ⟨?_,r⟩⟩
  rw [r,e]

private theorem seven : Paths.moves.length.log2=2 := by
  change Nat.log2 7=2
  have u : 2≤Nat.log2 7 := (Nat.le_log2 (by decide)).mpr (by decide)
  have v : Nat.log2 7<3 := (Nat.log2_lt (by decide)).mpr (by decide)
  omega

theorem adjacent_depth (a b : Place m) : (adjacent a b).depth≤6 := by
  have u (d : Move) : (arc a b d).depth≤1 := by
    unfold arc
    dsimp only
    split <;> simp [Formula.depth]
  have v := some_depth Paths.moves _ 1 u
  rw [seven] at v
  exact v

theorem adjacent_rank (a b : Place m) : Barrington.rank (adjacent a b)≤4 := by
  have u (d : Move) : Barrington.rank (arc a b d)≤1 := by
    unfold arc
    dsimp only
    split <;> simp [Barrington.rank]
  have v := some_rank Paths.moves _ 1 u
  rw [seven] at v
  exact v

end Rule30.Two.Reach
