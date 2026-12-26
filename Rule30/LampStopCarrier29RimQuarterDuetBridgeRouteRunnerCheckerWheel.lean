import Rule30.LampStopCarrier29RimQuarterDuetBridgeRouteRunnerCheckerStock
import Rule30.LampStopCarrier29RimQuarterDuetBridgeRouteRunnerCheckerCases

/-! A fixed eight-bit receiver driven by the two-tick clock.
The upper input digit is retained through the computed command. -/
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
set_option maxRecDepth 3400
set_option maxHeartbeats 3000000
set_option exponentiation.threshold 8192

namespace Adjust.Quarter.Duet.Bridge.Rings.Pilot.Route.Runner
namespace Product.Checker
open Rearm (West Machine)
namespace Dial
variable {x : Row} {n k m p t j : Nat} {a d e : Bool}

def ring (s : Nat) := (List.range s).map (fun r => turn (1+r))
def reg (a d e : Bool) := 1+64*d.toNat+128*(!(e ^^ a)).toNat
def residue (a d e : Bool) := (24*d.toNat+16*e.toNat+16*a.toNat)%32

theorem cycle : advance (ring 32) 129%2^8=129 := by decide +kernel
theorem layout (a d e : Bool) :
    advance (ring (residue a d e)) 129%2^8=reg a d e := by
  cases a <;> cases d <;> cases e <;> decide +kernel

theorem regCount (m : Nat) (a : Bool) :
    (2*laps (sum 2 (3*m) a))%32=residue a (low m) (upper m) := by
  have h := value m
  have g := value (m/2)
  have f := (arithmetic 2 (3*m) a).2.1
  rw [f,units,show (adjust (2+1)).2=25 by decide,residue,upper]
  omega

theorem ringDrive (h : Output x n k) (l : 453+32*p+j≤date k) :
    Shows (frame x (453+32*p)) n (ring j) := by
  intro i v
  simp only [ring,List.length_map,List.length_range] at v
  simp only [ring,List.getElem_map,List.getElem_range]
  rw [Quad.Pulse.Beat.Toggle.trit,←Ruler.add]
  exact (h.quiet _ (by omega)).trans
    (by unfold turn;rw [show (453+32*p+i)%2=(1+i)%2 by omega])

theorem stages (h : Output x n k) (g : Strip (frame x 453) n 8 129) :
    Strip (frame x (date k)) n 8 (advance (ring (2*laps k%32)) 129) := by
  have e := split k
  have u : Strip (frame x (453+32*(2*laps k/32))) n 8 129 := by
    rw [Ruler.add,show 32=(ring 32).length by simp [ring]]
    apply g.repeat
    · intro i
      have v := cycle
      have d := congrArg (fun w : Nat => w.testBit i.val) v
      simp only [Nat.testBit_mod_two_pow,i.isLt,decide_true,Bool.true_and] at d
      exact d
    intro r l
    simp only [ring,List.length_map,List.length_range] at l
    rw [show (ring 32).length=32 by simp [ring],←Ruler.add]
    exact ringDrive h (by omega)
  have y := u.apply (ringDrive h (p:=2*laps k/32) (j:=2*laps k%32) (by omega))
  rw [←Ruler.add,show (ring (2*laps k%32)).length=2*laps k%32 by simp [ring],
    show 453+32*(2*laps k/32)+2*laps k%32=date k by omega] at y
  exact y

theorem opened (l : 2≤n) (h : Output x n (sum 2 (3*m) a))
    (g : West x n=prepared (reference 2 true)) :
    Strip (frame x (date (sum 2 (3*m) a))) n 8 (reg a (low m) (upper m)) ∧
    Shows (frame x (date (sum 2 (3*m) a))) n (Checker.active a) := by
  have u := Rearm.release l (h.drive (t:=0) (r:=453) (by decide)
    (by rw [split];omega)) (s:=reference 2 true) (by rw [Ruler.origin];exact g)
  rw [Ruler.origin,show (wave 453).length=453 by simp [wave]] at u
  have d : Strip (frame x 453) n 8 129 := by
    intro i v
    rw [u,reference,six]
    exact (show ∀j : Fin 8,(if j.val=6+1 then true else Meter.seed j.val)=
      Nat.testBit 129 j.val by decide +kernel) ⟨i,v⟩
  have f := stages h d
  rw [regCount] at f
  refine ⟨f.residue (layout _ _ _),?_⟩
  have a' := h.active
  rw [(arithmetic _ _ _).1] at a'
  exact a'
end Dial
end Product.Checker

end Adjust.Quarter.Duet.Bridge.Rings.Pilot.Route.Runner
end Rule30.LampStop.Carrier29.Rim
