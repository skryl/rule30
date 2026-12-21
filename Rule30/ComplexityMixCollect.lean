import Rule30.ComplexityMixMerge

/-!
One ordinary Rule 30 row for all the tests at once. A passing
transfer only has to remember that at least one lane was high.
-/
namespace Rule30.Complexity.Uniform.Mix.Collect
open ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel.Field.Pair.Prime
open Positive (Pin Plan load)
open Parity (Program)
open SelectMap (Script)
set_option maxHeartbeats 4200000
set_option maxRecDepth 9600
set_option Elab.async false
variable {α β : Type} {n b d k : Nat}

open Reach (Path)

def pin (w : Script α) (j : Nat) :=
  SelectMap.wire w (SelectMap.site w+((j:Int)-↑(SelectMap.ticks w)))

theorem read (v : α → Bool) (w : Script α) :
    Balanced.predict (SelectMap.ticks w) (fun j=>load v (pin w j.val)) =
      decide (SelectMap.execute v w 2=2) := by
  have h : Rule30.run (HiddenTile.Fir.view (SelectMap.board (SelectMap.layout v w))
      (SelectMap.site w)) (SelectMap.ticks w) 0=decide (SelectMap.execute v w 2=2) := by
    rw [HiddenTile.Fir.view_run,HiddenTile.Fir.view,Int.add_zero,SelectMap.raw]
  rw [←h,Balanced.predict]
  apply light_cone
  intro i l r
  rw [Balanced.pad,dif_pos (by omega),pin,SelectMap.literal_wires,HiddenTile.Fir.view]
  congr 1
  change SelectMap.site w+((↑(i+↑(SelectMap.ticks w)).toNat:Int)-↑(SelectMap.ticks w))=SelectMap.site w+i
  omega

def grid (k b : Nat) := (List.finRange k).flatMap fun i=>(List.finRange b).map fun j=>(i,j)

theorem grid_size (k b : Nat) : (grid k b).length=k*b := by
  have a (l : List (Fin k)) :
      (l.flatMap (fun i=>(List.finRange b).map (fun j=>(i,j)))).length=l.length*b := by
    induction l with
    | nil => simp
    | cons i l ih =>
      rw [List.flatMap_cons,List.length_append,ih,List.length_map,List.length_finRange,
        List.length_cons,Nat.succ_mul,Nat.add_comm]
  rw [grid,a,List.length_finRange]

theorem every (i : Fin k) (j : Fin b) : (i,j) ∈ grid k b :=
  List.mem_flatMap.mpr ⟨i,allFin i,List.mem_map.mpr ⟨j,allFin j,rfl⟩⟩

def tasks (f : Fin k → Trial n b) (r : Fin b) (x z : Fin n) (d : Nat) (ij : Fin k × Fin b) :=
  member (f ij.1) (pack x r) z d ij.2

theorem result (f : Fin k → Trial n b) (r : Fin b) (x z : Fin n) (d : Nat) (g : Graph n) :
    let w := script (tasks f r x z d) (grid k b)
    Balanced.predict (SelectMap.ticks w) (fun j=>load g (pin w j.val))=true ↔
      ∃i,test (pack x r) z (2^d) (f i) g=true := by
  dsimp only
  rw [read,answer,List.any_eq_true]
  constructor
  · rintro ⟨⟨i,j⟩,_,a⟩
    rw [tasks,output] at a
    exact ⟨i,(exists_iff _).mpr ⟨j,a⟩⟩
  rintro ⟨i,h⟩
  obtain ⟨j,l⟩ := (exists_iff _).mp h
  refine ⟨(i,j),every i j,?_⟩
  rw [tasks,output]
  exact l

def deadline (n d : Nat) := time (10*(6*(n*(d+1)))^d) ((n*n+1)*(d+1))

theorem physical (x z : Fin n) (h : n≤2^d) :
    ∃a : Nat → Pin (Arc n),∀g : Graph n,
      Balanced.predict (deadline n d) (fun j=>load g (a j.val))=true ↔ Path g x z := by
  obtain ⟨f,u⟩ := cover (0 : Fin (d+1)) x z h (by rw [Nat.pow_succ,Nat.mul_comm];exact Nat.le_refl _)
  let p := tasks f 0 x z d
  let l := grid (n*n+1) (d+1)
  have c : SelectMap.ticks (script p l)=deadline n d := by
    rw [(cost p l (k:=10*(6*(n*(d+1)))^d) (fun i=>Parity.length _ _ _ _ _)).1,
      grid_size,deadline]
  refine ⟨pin (script p l),?_⟩
  intro g
  rw [←c,←u]
  exact result _ _ _ _ _ _

end Rule30.Complexity.Uniform.Mix.Collect
