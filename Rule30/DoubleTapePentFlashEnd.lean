import Rule30.DoubleTapePentFlashStock
import Rule30.DoubleTapeQuadLens

/-!
Every claimed occurrence would give a right-going marker 340
strides later. A late occurrence is impossible because the
nine-bit marker head cannot belong to the permanent stock.
-/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape.Pent.Flash
open Ruler Routing.Op
open Quad.Lens (Stripe reject head)
set_option Elab.async false

variable {x : Row} {q r : State} {k t u : Nat}

theorem Seen.travel (h : Seen k x q) :
    ∃ (a : Nat) (j : Int),3456≤a ∧ j≤ -106 ∧ ¬Stripe (run x a) j 9 := by
  obtain ⟨y,b,e⟩ := h.view
  let a := wait q+10*340
  let p := -810+(place q:Int)-9*340
  let j := p-4+a-drift k
  have z : 3456≤a ∧ j≤ -106 ∧ -4440≤p-4 := by
    have bounds (s : State) : 56≤wait s ∧ wait s≤158 ∧
        582≤place s ∧ wait s+place s≤772 := by decide +revert +kernel
    have := bounds q
    unfold j p a drift
    omega
  have lane := (b.lane.right 340).1
  rw [←Ruler.add] at lane
  refine ⟨a,j,z.1,z.2.1,reject (a:=282) ?_ (by decide +kernel)⟩
  intro i hi
  rw [show j+i=p-4+i+a-drift k by unfold j;omega,project e (by omega)]
  exact Quad.Lens.head lane i hi

theorem exclude (e : End (run x u) q) (le : u≤t+3456) :
    ¬(alarm k r).fires (run x t) := by
  intro f
  obtain ⟨w,j,l,h,z⟩ := (fires.mp f).travel
  apply z
  let n := t+w-u
  refine ⟨95+(j-n)+11*n,?_⟩
  intro i hi
  rw [←run_add,show t+w=u+n by unfold n;omega,run_add,e.away _ _ (by omega),stock]
  exact bit.same (by omega)

end Rule30.Rotor.Front.Pair.Compass.DoubleTape.Pent.Flash
