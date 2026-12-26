import Rule30.LampStopCarrier29RimQuarterDuetBridgeRouteRunnerCheckerPortALU

/-! Program a conditional displacement modulo sixteen. The active pulse
also preserves the independent polarity of the decision. -/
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
set_option maxHeartbeats 24000000
set_option exponentiation.threshold 8192

namespace Adjust.Quarter.Duet.Bridge.Rings.Pilot.Route.Runner
namespace Product.Checker
open Rearm (West Machine)
namespace Dial.FourBit.Port.Offset

variable {x : Row} {n m d : Nat} {a : Bool} {s : RingScan.Tape}

/-- Number of acquisitions for a displacement d on the four-digit clock.
Sixty-one charges preserve all four digits but transmit a nontrivial command. -/
def copies (d : Nat) := (61+88*d)%128
def code (d m : Nat) (a : Bool) := 88*m+copies d*a.toNat
def lag (d m : Nat) (a : Bool) := 2552*m+(29*copies d+23)*a.toNat
def sum (d m : Nat) (a : Bool) := m+d*a.toNat
def shadow (d m : Nat) (a : Bool) := m+(d+15)*a.toNat

theorem bounds (d : Nat) : 5≤copies d ∧ copies d≤125 ∧ copies d%8=5 := by
  unfold copies;omega

theorem encoding (d m : Nat) (a : Bool) :
    low (code d m a)=a ∧ (2*laps (code d m a))%128=phase (shadow d m a) a ∧
    date (code d m a)=453+lag d m a := by
  have e : low (code d m a)=a := by
    cases a <;> simp [code,copies,low] <;> omega
  rw [Dial.split,laps,e]
  unfold phase pass shadow lag code copies
  cases a <;> simp <;> omega

theorem phaseLock (d m : Nat) (a : Bool) :
    shadow d m a+a.toNat=sum d m a+16*a.toNat := by
  cases a <;> simp [shadow,sum] <;> omega

theorem drive (h : Output x n (code d m a)) {p j : Nat}
    (l : 453+128*p+j≤date (code d m a)) :
    Shows (frame x (453+128*p)) n (ring j) := by
  rw [show 128*p=32*(4*p) by omega]
  exact ringDrive h (by omega)

/-- At tick 453 the accelerated loader has finished installing 4377. -/
theorem armed (h : Output x n (code d m a)) (l : 2≤n)
    (g : West x n=prepared (entry s)) :
    West (frame x 453) n=entry s ∧ Strip (frame x 453) n 13 4377 := by
  have e := Dial.split (code d m a)
  have u := Rearm.release l (h.drive (t:=0) (r:=453) (by decide)
    (by rw [e];omega)) (s:=entry s) (by rw [Ruler.origin];exact g)
  rw [Ruler.origin,show (wave 453).length=453 by simp [wave]] at u
  refine ⟨u,?_⟩
  intro i e
  rw [u,entry,Rearm.prep,Rec.concat,if_pos e]
theorem loaded (h : Output x n (code d m a)) (l : 2≤n) (g : West x n=prepared (entry s)) :
    Strip (frame x (date (code d m a))) n 13 (base (shadow d m a) a) := by
  have e := Dial.split (code d m a)
  have b := (armed h l g).2
  have v : Strip (frame x (453+128*(2*laps (code d m a)/128))) n 13 4377 := by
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
  have y := v.apply (drive h (p:=2*laps (code d m a)/128) (j:=2*laps (code d m a)%128) (by omega))
  rw [←Ruler.add,show (ring (2*laps (code d m a)%128)).length=2*laps (code d m a)%128 by simp [ring],
    show 453+128*(2*laps (code d m a)/128)+2*laps (code d m a)%128=date (code d m a) by omega,
    (encoding _ _ _).2.1] at y
  exact y

theorem delivered (h : Output x n (code d m a)) (l : 2≤n) (g : West x n=prepared (entry s)) :
    Strip (frame x (date (code d m a)+4)) n 13 (result (shadow d m a) a) := by
  have f := h.active
  rw [(encoding _ _ _).1] at f
  have u : Shows (frame x (date (code d m a))) n ((Checker.active a).take 4) := by
    intro i d
    rw [List.getElem_take]
    exact f _ (by rw [List.length_take] at d;omega)
  have z := (loaded h l g).apply u
  rw [←Ruler.add,show ((Checker.active a).take 4).length=4 by cases a <;> decide] at z
  exact z

end Dial.FourBit.Port.Offset
end Product.Checker

end Adjust.Quarter.Duet.Bridge.Rings.Pilot.Route.Runner
end Rule30.LampStop.Carrier29.Rim
