import Rule30.TransitFetch

/-!
Prescribe an arbitrary literal continuation at the comparison
output. A staggered sequence of settings and a contiguous row
carry equivalent information, up to the requested width.
-/
namespace Rule30.Transit.Toggle
open Fetch (cell slot launch Ready Holds code delivered)
open Ruler (frame)

def Same (x y : Row) (k : Nat) := ∀ j, j<k → x (cell j)=y (cell j)

variable {x y : Row} {i j k : Nat}

theorem Same.stagger (h : Same x y k) (l : i<k) : slot x i=slot y i := by
  apply light_cone
  intro z lo hi
  unfold cell at lo hi
  have e := h (-3-z).toNat (by omega)
  rwa [cell,show (-3:Int)-↑(-3-z).toNat=z by omega] at e

theorem slots_unique (h : ∀ j, j<k → slot x j=slot y j) : Same x y k := by
  intro i l
  induction i using Nat.strongRecOn with
  | ind i ih =>
    let z : Row := fun a => if a< -2 then y a else x a
    have eq : slot x i=slot z i := by
      rw [h i l]
      apply light_cone
      intro a _ hi
      exact (if_pos (by unfold cell at hi;omega) : z a=y a).symm
    apply Classical.byContradiction
    intro ne
    have d : Rightmost x z (cell i) := by
      refine ⟨?_,?_⟩
      · rw [show z (cell i)=y (cell i) from if_pos (by unfold cell;omega)]
        exact ne
      intro a hi
      by_cases lo : a< -2
      · rw [show z a=y a from if_pos lo]
        have e := ih (-3-a).toNat (by unfold cell at hi;omega) (by unfold cell at hi;omega)
        rwa [cell,show (-3:Int)-↑(-3-a).toNat=a by omega] at e
      exact (if_neg lo : z a=x a).symm
    exact (Ruler.front d (i/2)).1 eq

end Rule30.Transit.Toggle
