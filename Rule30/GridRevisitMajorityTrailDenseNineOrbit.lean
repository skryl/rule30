import Rule30.GridRevisitMajorityTrailDenseNinePlan

/-!
An arbitrary western continuation and a shared eastern clock. Repeated nonlinear updates and every 512-way equality query belong to the same unedited trajectory.
-/
namespace Rule30.Grid.Revisit.Majority.Trail.Dense
open Ruler (frame)
set_option maxHeartbeats 3500000
set_option maxRecDepth 3500
set_option Elab.async false
variable {x y z : Row} {j i : Int} {n d k p t : Nat}

namespace Nine
variable {a b : Word} {w : Nat}

def Holds (x : Row) (a : Word) := ∀i : Int,0≤i → x i=row a i

theorem Lane.later (h : Lane w a x) (k : Nat) : Lane (raise k w) a (frame x k) := by
  induction k generalizing w x with
  | zero => rwa [Ruler.origin]
  | succ k ih =>
    rw [raise,Nat.add_comm k 1,Ruler.add]
    exact ih h.tick

theorem Holds.stays (h : Holds x a) (k : Nat) :
    ∀i : Int,0≤i → frame x k i=frame (row a) k i :=
  Ruler.same h k

theorem Holds.ready (h : Holds x a) : Lane seed a x :=
  ⟨fun j l=>((Nine.ready a).bits _ l).trans (h j (by omega)).symm,
    fun i l=>(h i (by omega)).trans (narrow _ (.inr l))⟩

theorem Lane.conclude (h : Lane w a x) (c : block w a=guard+b.val) : Holds x b := by
  intro i l
  by_cases u : 30≤i
  · rw [h.east i u,narrow b (.inr u)]
  have p:=h.bits i.toNat (by omega)
  rw [Int.toNat_of_nonneg l,Nine.read c (by omega)] at p
  rw [row,if_pos (by omega),p]

theorem Holds.turn (h : Holds x a) : Holds (frame x 128) (map a) :=
  (h.ready.later _).conclude (rises a)

theorem Holds.run (h : Holds x a) (k : Nat) :
    Holds (frame x (128*k)) (repeatMap a k) := by
  induction k with
  | zero => simpa [repeatMap,Ruler.origin]
  | succ k ih => rw [Nat.mul_succ,Ruler.add,repeatMap];exact ih.turn

theorem Holds.returns (h : Holds x a) (k : Nat) : Holds (frame x (4096*k)) a := by
  induction k with
  | zero => simpa [Ruler.origin]
  | succ k ih =>
    rw [Nat.mul_succ,Ruler.add]
    exact (ih.ready.later 4096).conclude (by rw [period];exact (layout a).1)

theorem Holds.same_window (h : Holds x a) : Window x t n ↔ Window (row a) t n := by
  rw [window,window]
  constructor
  · intro z i l r
    rw [←h.stays t i l,z i l r]
  intro z i l r
  rw [h.stays t i l,z i l r]

theorem id (h : row a=row b) : a=b := by
  apply Fin.ext
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases u : i<9
  · rw [←pin a u,←pin b u,h]
  have c : ∀a : Word,a.val>>>9=0 := by decide +kernel
  have r := congrArg (fun k=>Nat.testBit k (i-9)) ((c a).trans (c b).symm)
  dsimp only at r
  rwa [Nat.testBit_shiftRight,Nat.testBit_shiftRight,Nat.add_sub_cancel' (by omega)] at r

theorem determines (m : Window (row a) t 4) (n : Window (row b) t 4) : a=b := by
  apply Classical.byContradiction
  intro ne
  have g : row a≠row b := fun e=>ne (id e)
  obtain ⟨j,d⟩:=exists_rightmost (r:=8) g (fun i l=>fixed a b (.inr (by omega)))
  have c : 0≤j ∧ j≤8 := by
    apply Classical.byContradiction
    intro h
    exact d.1 (fixed _ _ (by omega))
  exact reject m d c.1 c.2 n

theorem query (a : Word) :
    ∃t≤1924,∀{x : Row} {b : Word},Holds x b → ∀k,
      (Window x (4096*k+t) 4 ↔ b=a) := by
  obtain ⟨t,l,m⟩:=visits a
  refine ⟨t,l,?_⟩
  intro x b h k
  rw [window,Ruler.add,←window,(h.returns k).same_window]
  exact ⟨fun v=>determines v m,by rintro rfl;exact m⟩

end Nine

end Rule30.Grid.Revisit.Majority.Trail.Dense
