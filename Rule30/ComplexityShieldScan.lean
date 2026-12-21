import Rule30.ComplexityShieldPorts
import Rule30.ComplexityShieldSensors
import Rule30.ComplexityThirty

/-! Two sparse scanners, with a separate literal wire at every query.
The placement is more expensive than a general prepared board. -/
namespace Rule30.Complexity.Sweep.Drift.Isolated
set_option maxHeartbeats 2500000
set_option maxRecDepth 6000
set_option Elab.async false

variable {α : Type} {n : Nat}
open RingScan
open ForwardLoom.Bobbin.Relay Shadow.Control
open Rail.Profile.Fifteen.Branch.Pick.Short.Twin Stage
open Rail.Profile.TwentyThree.ArrayBit.Parallel Field Pair.Trio.Logic Store
variable {x s : Tape} {j i : Nat}
variable (g : Sensor) (r : Schedule α n) (d : Nat) (v : α → Bool)

open Pair.Prime

/-- One board works for all assignments by substitution of unsigned
variables. The same time and site serve every assignment. -/
def Direct (w : List (Layer α n)) (pos : 0<n) (a : Nat) : Prop :=
  (∀v, Rule30.run (window g r d v (order w)) (time r d (order w))
      (site g r d (order w)) = decide ((evaluate v w ⟨0,pos⟩).val=0)) ∧
  (∀z, (∃c : Bool,∀v,window g r d v (order w) z=c) ∨
       (∃k : α,∀v,window g r d v (order w) z=v k)) ∧
  9*age r d (order w).length+a = a*10^(w.length*n)

theorem direct (b : g.Works r) (density : g.ticks=12*d)
    (frame : Shield.Frame g.pack g.width (12*d))
    (w : List (Layer α n)) (pos : 0<n) :
    Direct g r d w pos (10*d+303*r.length) := by
  refine ⟨fun v => program g r d v b density w pos,unsigned g r d frame (order w),?_⟩
  rw [size]
  exact periods r d _

theorem ten (w : List (Layer α 10)) :
    Direct Weight.Range.Sparse.sensor (tenCode.scan α) 48 w (by decide) 17145 :=
  direct _ _ _ (tenWorks α) rfl Shield.short _ _

theorem thirty (w : List (Layer α 30)) :
    Direct Thirty.sensor (thirtyCode.scan α) 2521 w (by decide) 600001 := by
  have u := direct Thirty.sensor (thirtyCode.scan α) 2521 (thirtyWorks_of Thirty.checkedRows α)
    rfl Shield.long w (by decide)
  rw [show (thirtyCode.scan α).length=1897 by rfl] at u
  exact u

end Rule30.Complexity.Sweep.Drift.Isolated
