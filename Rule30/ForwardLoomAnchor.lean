import Rule30.ForwardLoomTollResult

/-! A fixed-horizon splice. The target contains no information
from the incoming signal. -/
namespace Rule30.ForwardLoom.Anchor
open Ruler (frame)
open Quick.Seven.Library.Steer.Back (repair restore)
open Rotor.Front.Pair.Compass.Queue.Flare

def mount (x : Row) (t : Nat) (k : Int) (y : Row) : Row :=
  match t with
  | 0 => fun i => if i<k then y i else x i
  | u+1 => repair x (u+1) (k-1) y

theorem mounted (x : Row) (t : Nat) (k : Int) (y : Row) :
    (∀ i≥k-↑t,mount x t k y i=x i) ∧
    (∀ i<k,run (mount x t k y) t i=y i) := by
  let a : Row := fun i => if i<k then y i else run x t i
  have f : mount x t k y=repair x t (k-1) a := by
    cases t with
    | zero => rfl
    | succ t =>
      have e : ∀ i≤k-1,y i=a i := fun i hi => (if_pos (by omega)).symm
      rw [mount,repair,repair,Key.identical e]
  rw [f]
  have r : ∀ i>k-1,a i=run x t i := fun i hi => if_neg (by omega)
  have z := restore r
  exact ⟨fun i hi => z.2 0 (by omega) _ (by omega),
    fun i hi => (congrFun z.1 i).trans (if_pos hi)⟩

theorem determined {x y : Row} {t : Nat} {k : Int}
    (a : ∀ j≥k,x j=y j) {i : Int}
    (b : ∀ j≥i,frame x t j=frame y t j) : x i=y i := by
  apply Classical.byContradiction
  intro h
  have z : x≠y := fun e => h (congrFun e _)
  obtain ⟨j,g⟩ := exists_rightmost (r:=k) z (fun j l => a j (by omega))
  have f : i≤j := by
    apply Classical.byContradiction
    intro d
    exact h (g.2 i (by omega))
  exact (Ruler.front g t).1 (b j f)

theorem mounted_eq {x z y : Row} {k : Int} {t : Nat}
    (a : ∀ i≥k-↑t,z i=x i)
    (b : ∀ i<k,run z t i=y i) : mount x t k y=z := by
  have m := mounted x t k y
  have e : ∀ i≥k-↑t,mount x t k y i=z i := fun i hi => (m.1 i hi).trans (a i hi).symm
  funext i
  apply determined (t:=t) e
  intro j _
  by_cases h : k≤j+↑t
  · exact Ruler.same e _ j (by omega)
  exact (m.2 _ (by omega)).trans (b _ (by omega)).symm

end Rule30.ForwardLoom.Anchor
