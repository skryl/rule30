import Rule30.TransitPanelMachine

/-!
The interval maps work with all data, even if independently prepared
at a load or a write. In particular the return interval acts as the
identity on the three observed bits for every value of the spacer.
-/
namespace Rule30.Transit.Panel
open Ruler

variable {x y : Row} {j : Int} {d : Nat} {p : Bool}

theorem Matches.observe (h : Matches x y (j-4)) : read x j=read y j :=
  congrArg Cells.read h.cells

theorem Captures.copy (h : Captures x j d p) (m : Above y x j) : Captures y j d p := by
  intro z q
  rw [h z (fun k u => (m k u).symm.trans (q k u))]
  have v : bias x j d=bias y j d := by
    unfold bias
    apply congrArg (fun w => listen (frame w d) j)
    funext k
    by_cases w : k>j-3
    · simp [w,m k w]
    simp [w]
  rw [v]

namespace Port
variable (s : Port) (g : Program) (n : Nat)

private theorem predecessor (t : Nat) (m : Matches y (frame s.x t) s.j) :
    ∃ z, s.Ready z ∧ Matches (frame z t) y (s.j-4) := by
  let u := s.p*16*(t+1)
  have le : t≤u := by
    have hp : 1≤s.p*16 := Nat.le_trans (show 1≤Packed.ticks*16 by decide)
      (Nat.mul_le_mul_right 16 s.enough)
    exact Nat.le_trans (Nat.le_succ t) (Nat.le_mul_of_pos_left _ hp)
  have h : Matches (frame y s.p) y s.j := by
    have b := s.returns.time t
    rw [← add,Nat.add_comm,add] at b
    exact ((m.time _).join b).join m.swap
  refine ⟨frame y (u-t),?_,?_⟩
  · have z := m.time (u-t)
    rw [← add,Nat.add_sub_of_le le] at z
    exact z.join (fun _ v => s.returns.full.times (t+1) _ (by omega))
  rw [← add,Nat.sub_add_cancel le]
  exact h.full.times _

/-- The actual interval from load to write is the requested instruction
on all inputs, including when the surrounding row is changed below D. -/
theorem instruction (m : Matches y (frame s.x (s.load g n)) s.j) :
    let d := s.write g n-s.load g n
    let u := read y s.j
    read (frame y d) s.j=(g n).op.act u ∧
      Captures (frame y d) s.j (s.sense g n-s.write g n) ((g n).probe u.a u.b) := by
  obtain ⟨z,h,k⟩ := s.predecessor _ m
  have v := k.time (s.write g n-s.load g n)
  rw [← add,Nat.add_sub_of_le (Nat.le_of_lt (s.order g n).2.1)] at v
  dsimp only
  rw [← k.observe,← v.observe,h.computes]
  exact ⟨rfl,(h.controls g n).copy (fun i u => v.swap i (by omega))⟩

/-- Reload the same three bits, even after replacing the entire
register, spacer and lower tape at the earlier write. -/
theorem keep (m : Matches y (frame s.x (s.write g n)) s.j) :
    read (frame y (s.load g (n+1)-s.write g n)) s.j=read y s.j := by
  obtain ⟨z,h,k⟩ := s.predecessor _ m
  have u := s.order g n
  have v := k.time (s.load g (n+1)-s.write g n)
  rw [← add,Nat.add_sub_of_le (show s.write g n≤s.load g (n+1) by omega)] at v
  rw [← v.observe,h.reloads,k.observe]

theorem reuse (m : Matches y (frame s.x (s.write g n)) s.j) :
    read (frame y (s.write g (n+1)-s.write g n)) s.j=(g (n+1)).op.act (read y s.j) := by
  have u := s.order g n
  have v := s.order g (n+1)
  have w := m.time (s.load g (n+1)-s.write g n)
  rw [← add,Nat.add_sub_of_le (show s.write g n≤s.load g (n+1) by omega)] at w
  rw [show s.write g (n+1)-s.write g n=(s.load g (n+1)-s.write g n)+
      (s.write g (n+1)-s.load g (n+1)) by omega,add,(s.instruction g (n+1) w).1,s.keep g n m]

end Port
end Rule30.Transit.Panel
