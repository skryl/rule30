import Rule30.LampStopCarrier29RimQuarterDuetBridgeRouteRunnerCheckerThreeBoard

/-! A 13-cell timing receiver gives four raw binary digits.
The control enters the elapsed time. No additional logical effect
of its polarity on these four digits is claimed. -/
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
set_option maxRecDepth 6400
set_option maxHeartbeats 40000000
set_option exponentiation.threshold 8192

namespace Adjust.Quarter.Duet.Bridge.Rings.Pilot.Route.Runner
namespace Product.Checker
open Rearm (West Machine)
namespace Dial.FourBit
open Meter (strip)
variable {x : Row} {n m : Nat} {a : Bool}

def k (m : Nat) (a : Bool) := 88*m+21*a.toNat
def pass (m : Nat) (a : Bool) := 120*m+120*a.toNat
def phase (m : Nat) (a : Bool) := pass m a%128
def field : RingScan.Tape := (4377:Nat).testBit
def base (m : Nat) (a : Bool) := advance (ring (phase m a)) 4377
def result (m : Nat) (a : Bool) := advance ((Checker.active a).take 4) (base m a)
def third (m : Nat) := low (m/4)

theorem cycle : advance (ring 128) 4377%2^13=4377 := by decide +kernel

theorem schedule (m : Nat) (a : Bool) :
    low (k m a)=a ∧ (2*laps (k m a))%128=phase m a ∧
    date (k m a)=453+2552*m+632*a.toNat := by
  have e : low (k m a)=a := by cases a <;> simp [k,low] <;> omega
  rw [laps,date,age,show decide (k m a%2=1)=a by exact e,e]
  unfold phase pass k
  cases a <;> simp [low] <;> omega

theorem table : ∀m : Fin 16,∀a : Bool,
    (result m.val a).testBit 6=low (m.val+a.toNat) ∧
    (result m.val a).testBit 7=upper (m.val+a.toNat) ∧
    (result m.val a).testBit 9=third (m.val+a.toNat) ∧
    (result m.val a).testBit 12=low ((m.val+a.toNat)/8) := by decide +kernel

theorem bits (m : Nat) (a : Bool) :
    (result m a).testBit 6=low (m+a.toNat) ∧
    (result m a).testBit 7=upper (m+a.toNat) ∧
    (result m a).testBit 9=third (m+a.toNat) ∧
    (result m a).testBit 12=low ((m+a.toNat)/8) := by
  have e := table ⟨m%16,by omega⟩ a
  dsimp only [result,base,phase,pass] at e ⊢
  rw [show (120*(m%16)+120*a.toNat)%128=(120*m+120*a.toNat)%128 by omega,
    show low (m%16+a.toNat)=low (m+a.toNat) by unfold low;congr 2;omega,
    show upper (m%16+a.toNat)=upper (m+a.toNat) by unfold upper low;congr 2;omega,
    show third (m%16+a.toNat)=third (m+a.toNat) by unfold third low;congr 2;omega,
    show low ((m%16+a.toNat)/8)=low ((m+a.toNat)/8) by unfold low;congr 2;omega] at e
  exact e

theorem drive (h : Output x n (k m a)) {p j : Nat} (l : 453+128*p+j≤date (k m a)) :
    Shows (frame x (453+128*p)) n (ring j) := by
  rw [show 128*p=32*(4*p) by omega]
  exact ringDrive h (by omega)

theorem loaded (h : Output x n (k m a)) (l : 2≤n) (g : West x n=prepared field) :
    Strip (frame x (date (k m a))) n 13 (base m a) := by
  have e := Dial.split (k m a)
  have u := Rearm.release l (h.drive (t:=0) (r:=453) (by decide)
    (by rw [e];omega)) (s:=field) (by rw [Ruler.origin];exact g)
  rw [Ruler.origin,show (wave 453).length=453 by simp [wave]] at u
  have b : Strip (frame x 453) n 13 4377 := by intro i _;rw [u];rfl
  have v : Strip (frame x (453+128*(2*laps (k m a)/128))) n 13 4377 := by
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
  have y := v.apply (drive h (p:=2*laps (k m a)/128) (j:=2*laps (k m a)%128) (by omega))
  rw [←Ruler.add,show (ring (2*laps (k m a)%128)).length=2*laps (k m a)%128 by simp [ring],
    show 453+128*(2*laps (k m a)/128)+2*laps (k m a)%128=date (k m a) by omega,
    (schedule _ _).2.1] at y
  exact y

theorem delivered (h : Output x n (k m a)) (l : 2≤n) (g : West x n=prepared field) :
    Strip (frame x (date (k m a)+4)) n 13 (result m a) := by
  have f := h.active
  rw [(schedule _ _).1] at f
  have u : Shows (frame x (date (k m a))) n ((Checker.active a).take 4) := by
    intro i d
    rw [List.getElem_take]
    exact f _ (by rw [List.length_take] at d;omega)
  have z := (loaded h l g).apply u
  rw [←Ruler.add,show ((Checker.active a).take 4).length=4 by cases a <;> decide] at z
  exact z
end Dial.FourBit
end Product.Checker

end Adjust.Quarter.Duet.Bridge.Rings.Pilot.Route.Runner
end Rule30.LampStop.Carrier29.Rim
