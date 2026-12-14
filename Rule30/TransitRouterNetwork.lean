import Rule30.TransitRouterEdit

/-!
The calibrated program, each neighboring pair of gates and the
terminal scan all run on one finite patch with blank exteriors.
-/
namespace Rule30.Transit.Router
open Ruler Panel
open HeadContact (Train Reaches Stops digit probe write)

variable (bs : List Bool) (b d : Bool) (h : Nat)

theorem stages (left right : List Bool) (u : Bool) (t : Nat)
    (part : code bs b=left++u::right) :
    let g := root.descend left
    let x := frame (seed bs b d h) t
    (∃ k<g.p, ∀ n : Nat, g.Cell u (frame x (k+g.p*n))) ∧
      (g.turn x → g.Cell u x ∧ (g.emit x ↔ (x g.j ^^ u)=true)) := by
  rw [shape,part,← add]
  exact ⟨root.recurrent left u right _,
    (root.stage_live left u right _).visible (Base.clear root_blank _)⟩

theorem serial (left right : List Bool) (u v : Bool) (t : Nat)
    (part : code bs b=left++u::v::right) :
    let g := root.descend left
    let z := g.child u
    let x := frame (seed bs b d h) t
    ∃ k<z.p, ∀ n : Nat, g.Link u v (frame x (k+z.p*n)) := by
  rw [shape,part,← add]
  exact root.connections u v left right _

theorem memory (a : (d ^^ b)=true) :
    let x := frame (seed bs b d h) 1
    let g := ((core bs).child b).e
    ∃ i, Stops x g.site (g.distance i) ∧
      (∀ j, Reaches x g.site (g.distance j) ↔ j≤i) ∧
      h%2^(i+1)=2^i-1 ∧ (h+1)%2^(i+1)=2^i ∧ h/2^(i+1)=(h+1)/2^(i+1) := by
  dsimp only
  rw [seed,(core bs).enabled b d h a]
  exact Train.ripple _ _

theorem written (a : (d ^^ b)=true) (k : Nat) (p : 2^k ∣ h+1) :
    let g := ((core bs).child b).e
    let x := frame (seed bs b d h) 1
    let t := g.period*2^k
    Reaches x g.site (g.distance k) ∧
      probe x g.site (g.distance k)= !digit h k ∧
      write x g.site (g.distance k)= !digit (h+1) k ∧
      probe (frame x t) g.site (g.distance k)=write x g.site (g.distance k) ∧
      ∀ m, 0<m → m<2^k → ¬Reaches (frame x (g.period*m)) g.site (g.distance k) := by
  let g := ((core bs).child b).e
  have v := (g.scheduled _ _).mpr p
  have z := g.visit v
  have r := g.reuse v
  dsimp only
  rw [seed,Base.enabled _ _ _ _ a]
  refine ⟨v,z.2.1,z.2.2,?_,fun m l u => ?_⟩
  · rw [Train.install,← Train.phase_add]
    exact r.2.1
  rw [Train.install,← Train.phase_add]
  exact r.2.2 m l u

end Rule30.Transit.Router
