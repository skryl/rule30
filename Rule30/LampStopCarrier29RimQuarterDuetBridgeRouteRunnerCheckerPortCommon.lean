import Rule30.LampStopCarrier29RimQuarterDuetBridgeRouteRunnerCheckerPortAction

/-! A common pre-increment tick exposes the four original bits and the
computed command together, even when the increment is delayed. -/
namespace Rule30.LampStop.Carrier29.Rim
open RingScan Carry
open Ruler (frame)
open ForwardLoom.Bobbin.Relay
open Rail Profile Fifteen Branch Pick Short Twin Stage Growth
open Shadow.Control Counter
open TwentyThree.ArrayBit.Parallel
open Grid.Revisit.Visit
open Quad.Pulse.Beat.Toggle (trit Shows)
open Quad.Pulse.Beat.Toggle.Meet

set_option Elab.async false
set_option maxRecDepth 7200
set_option maxHeartbeats 1700000
set_option exponentiation.threshold 8192

namespace Adjust.Quarter.Duet.Bridge.Rings.Pilot.Route.Runner
namespace Product.Checker
open Rearm (West Machine)
namespace Dial.FourBit.Port.Offset

attribute [local irreducible] Rule30.run Ruler.frame
variable {x : Row} {n m d : Nat} {a : Bool} {s : RingScan.Tape}

def aperture (a : Bool) := if a then ring 5 else Checker.active false
def packet (m : Nat) (a : Bool) := advance ((aperture a).take 4) (base m false)
def edge (a : Bool) := if a then warm else cold
def Window (x : Row) (n m : Nat) (a : Bool) :=
  Strip x n 13 (packet m a) ∧ Shows x n [edge a]

theorem waitFor (d m : Nat) (a : Bool) :
    date (code d m false)≤date (code d m a) := by
  rw [(encoding d m false).2.2,(encoding d m a).2.2]
  simp [lag]
theorem common (h : Output x n (code d m a)) (l : 2≤n) (g : West x n=prepared (entry s)) :
    Strip (frame x (date (code d m false))) n 13 (base m false) := by
  have e := Dial.split (code d m false)
  have p := waitFor d m a
  have b := (armed h l g).2
  have v : Strip (frame x (453+128*(2*laps (code d m false)/128))) n 13 4377 := by
    rw [Ruler.add,show 128=(ring 128).length by simp [ring]]
    apply b.repeat
    · intro i
      have d := congrArg (fun w : Nat => w.testBit i.val) cycle
      simp only [Nat.testBit_mod_two_pow,i.isLt,decide_true,Bool.true_and] at d
      exact d
    intro r q
    simp only [ring,List.length_map,List.length_range] at q
    rw [show (ring 128).length=128 by simp [ring],←Ruler.add]
    exact drive h (by omega)
  have y := v.apply (drive h (p:=2*laps (code d m false)/128) (j:=2*laps (code d m false)%128) (by omega))
  rw [←Ruler.add,show (ring (2*laps (code d m false)%128)).length=2*laps (code d m false)%128 by simp [ring],
    show 453+128*(2*laps (code d m false)/128)+2*laps (code d m false)%128=date (code d m false) by omega,
    (encoding _ _ _).2.1] at y
  simpa only [shadow,Bool.toNat_false,Nat.mul_zero,Nat.add_zero] using y


theorem driven (h : Output x n (code d m a)) :
    Shows (frame x (date (code d m false))) n (aperture a) := by
  cases a
  · have f := h.active
    rw [(encoding _ _ _).1] at f
    exact f
  have l := early d m true (by simp [high])
  have e := (encoding d m true).2.2
  have t := (encoding d m false).2.2
  have u : date (code d m false)+5≤date (code d m true) := by
    rw [t,e]
    have b := (bounds d).1
    simp [lag]
    omega
  have g := Dial.split (code d m false)
  change Shows _ _ (ring 5)
  intro i v
  simp only [ring,List.length_map,List.length_range] at v
  simp only [ring,List.getElem_map,List.getElem_range]
  rw [Quad.Pulse.Beat.Toggle.trit,←Ruler.add]
  exact (h.quiet _ (by omega)).trans
    (by unfold turn;rw [show (date (code d m false)+i)%2=(1+i)%2 by omega])

theorem handover (h : Output x n (code d m a)) (l : 2≤n) (g : West x n=prepared (entry s)) :
    Window (frame x (date (code d m false)+4)) n m a := by
  have f := driven h
  have u : Shows (frame x (date (code d m false))) n ((aperture a).take 4) := by
    intro i d
    rw [List.getElem_take]
    exact f _ (by rw [List.length_take] at d;omega)
  have z := (common h l g).apply u
  rw [←Ruler.add,show ((aperture a).take 4).length=4 by cases a <;> decide] at z
  refine ⟨z,?_⟩
  intro i v
  have e := f 4 (by cases a <;> decide)
  have y : i=0 := by simp at v;omega
  subst i
  rw [Quad.Pulse.Beat.Toggle.trit,Ruler.origin, Ruler.add]
  exact e.trans (by cases a <;> rfl)

end Dial.FourBit.Port.Offset
end Product.Checker

end Adjust.Quarter.Duet.Bridge.Rings.Pilot.Route.Runner
end Rule30.LampStop.Carrier29.Rim
