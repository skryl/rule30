import Rule30.LampStopCarrier29RimQuarterDuetBridgeRouteRunnerCheckerCompute

/-! A second eight-cell receiver. Four ticks
after the first change, three adjacent binary places of the
incremented input are present simultaneously. -/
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
set_option maxHeartbeats 10000000
set_option exponentiation.threshold 8192

namespace Adjust.Quarter.Duet.Bridge.Rings.Pilot.Route.Runner
namespace Product.Checker
open Rearm (West Machine)
namespace Dial.ThreeBit
open Meter (strip)
variable {x : Row} {n m : Nat} {a : Bool}

def k (m : Nat) (a : Bool) := 56*m+51*a.toNat
def pass (m : Nat) (a : Bool) := 24*m+30*a.toNat
def phase (m : Nat) (a : Bool) := pass m a%64
def field : RingScan.Tape := (6:Nat).testBit
def base (m : Nat) (a : Bool) := advance (ring (phase m a)) 6
def result (m : Nat) (a : Bool) := advance ((Checker.active a).take 4) (base m a)
def third (m : Nat) := low (m/4)

theorem cycle : advance (ring 64) 6%2^8=6 := by decide +kernel

theorem schedule (m : Nat) (a : Bool) :
    low (k m a)=a ∧ (2*laps (k m a))%64=phase m a ∧
    date (k m a)=453+1624*m+1502*a.toNat := by
  have e : low (k m a)=a := by cases a <;> simp [k,low] <;> omega
  rw [laps,date,age,show decide (k m a%2=1)=a by exact e,e]
  unfold phase pass k
  cases a <;> simp [low] <;> omega

theorem table : ∀m : Fin 8,∀a : Bool,
    (result m.val a).testBit 4=low (m.val+a.toNat) ∧
    (result m.val a).testBit 5=upper (m.val+a.toNat) ∧
    (result m.val a).testBit 7=third (m.val+a.toNat) ∧
    (result m.val a).testBit 3=a := by decide +kernel

theorem bits (m : Nat) (a : Bool) :
    (result m a).testBit 4=low (m+a.toNat) ∧
    (result m a).testBit 5=upper (m+a.toNat) ∧
    (result m a).testBit 7=third (m+a.toNat) ∧
    (result m a).testBit 3=a := by
  have e := table ⟨m%8,by omega⟩ a
  dsimp only [result,base,phase,pass] at e ⊢
  rw [show (24*(m%8)+30*a.toNat)%64=(24*m+30*a.toNat)%64 by omega,
    show low (m%8+a.toNat)=low (m+a.toNat) by unfold low;congr 2;omega,
    show upper (m%8+a.toNat)=upper (m+a.toNat) by unfold upper low;congr 2;omega,
    show third (m%8+a.toNat)=third (m+a.toNat) by unfold third low;congr 2;omega] at e
  exact e

theorem drive (h : Output x n (k m a)) {p j : Nat} (l : 453+64*p+j≤date (k m a)) :
    Shows (frame x (453+64*p)) n (ring j) := by
  rw [show 64*p=32*(2*p) by omega]
  exact ringDrive h (by omega)

theorem loaded (h : Output x n (k m a)) (l : 2≤n) (g : West x n=prepared field) :
    Strip (frame x (date (k m a))) n 8 (base m a) := by
  have e := Dial.split (k m a)
  have u := Rearm.release l (h.drive (t:=0) (r:=453) (by decide)
    (by rw [e];omega)) (s:=field) (by rw [Ruler.origin];exact g)
  rw [Ruler.origin,show (wave 453).length=453 by simp [wave]] at u
  have b : Strip (frame x 453) n 8 6 := by intro i _;rw [u];rfl
  have v : Strip (frame x (453+64*(2*laps (k m a)/64))) n 8 6 := by
    rw [Ruler.add,show 64=(ring 64).length by simp [ring]]
    apply b.repeat
    · intro i
      have d := congrArg (fun w : Nat => w.testBit i.val) cycle
      simp only [Nat.testBit_mod_two_pow,i.isLt,decide_true,Bool.true_and] at d
      exact d
    intro r q
    simp only [ring,List.length_map,List.length_range] at q
    rw [show (ring 64).length=64 by simp [ring],←Ruler.add]
    exact drive h (by omega)
  have y := v.apply (drive h (p:=2*laps (k m a)/64) (j:=2*laps (k m a)%64) (by omega))
  rw [←Ruler.add,show (ring (2*laps (k m a)%64)).length=2*laps (k m a)%64 by simp [ring],
    show 453+64*(2*laps (k m a)/64)+2*laps (k m a)%64=date (k m a) by omega,
    (schedule _ _).2.1] at y
  exact y

theorem delivered (h : Output x n (k m a)) (l : 2≤n) (g : West x n=prepared field) :
    Strip (frame x (date (k m a)+4)) n 8 (result m a) := by
  have f := h.active
  rw [(schedule _ _).1] at f
  have u : Shows (frame x (date (k m a))) n ((Checker.active a).take 4) := by
    intro i d
    rw [List.getElem_take]
    exact f _ (by rw [List.length_take] at d;omega)
  have z := (loaded h l g).apply u
  rw [←Ruler.add,show ((Checker.active a).take 4).length=4 by cases a <;> decide] at z
  exact z
end Dial.ThreeBit
end Product.Checker

end Adjust.Quarter.Duet.Bridge.Rings.Pilot.Route.Runner
end Rule30.LampStop.Carrier29.Rim
