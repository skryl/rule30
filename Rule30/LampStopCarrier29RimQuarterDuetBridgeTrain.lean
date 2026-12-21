import Rule30.LampStopCarrier29RimQuarterDuetBridgeAlign
import Rule30.LampStopCarrier29RimQuarterDuetBridgeRepeat
import Rule30.LampStopCarrier29RimQuarterDuetBridgeEpoch

/-! Arbitrarily many real calls of the same programmed controller
before a scheduled all-time detector. Each call has a raw input operand
and a raw output from a fresh count. The two background phases remain
fixed across capacities, controllers and numbers of calls. The interval
is exponential in the finite aperture. -/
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
set_option maxRecDepth 15000
set_option maxHeartbeats 110000000
set_option exponentiation.threshold 2048

namespace Adjust.Quarter.Duet.Bridge.Launch
open Grid.Revisit.PhaseCounter
open HiddenTile.Register (detector)

def bank (K M : Nat) (c : Controller) := pad K M c Epoch.identity
def pairs (c : Controller) := (c.span+903+31344*35+1)/2
def reserve (c : Controller) := (31+pairs c).log2-4
def gap (c : Controller) (m : Nat) := Mixed.rounds (reserve c) (pairs c) m
def contactAt (K i : Nat) := Wall.boot (16*K)+moment true i
def reportAt (K M : Nat) (c : Controller) (i : Nat) :=
  contactAt K i+c.delay (bank K M c)+29
def runBank (K M : Nat) (c : Controller) (w : List Bool) :=
  board K M c (bank K M c) w
def active (w : List Bool) (m : Nat) := decide (0<m ∨ 0<w.count true)

theorem room (c : Controller) :
    31+pairs c<2^(5+reserve c) := by
  rw [←Nat.log2_lt (by omega : 31+pairs c≠0),reserve]
  omega

theorem widthOK (K M : Nat) (c : Controller) : c.aperture (bank K M c)≤2*pairs c := by
  rw [Controller.aperture,bank,padded,
    show Epoch.identity.length=1 from rfl,pairs]
  have := short K M c Epoch.identity
  omega

theorem changeAt (K M : Nat) (c : Controller) (b : Bool) :
    Return.tally b (bank K M c)=b.toNat := (same _ _ _ _ _).trans (Epoch.one b)

private theorem roundsPos (h k m : Nat) : 0<Mixed.rounds h k m ↔ 0<m := by
  constructor
  · intro v
    apply Nat.pos_of_ne_zero
    intro e
    simp [Mixed.rounds,e] at v
  exact fun v => Nat.mul_pos (by decide) (Nat.mul_pos (Nat.two_pow_pos _) v)

theorem positive (c : Controller) (m : Nat) : 0<gap c m ↔ 0<m :=
  roundsPos _ _ _

variable {K M m i : Nat} {w : List Bool} {c : Controller}

theorem test (e : i+gap c m=delay M) (w : List Bool) :
    decide (i<delay M+w.count true)=active w m := by
  have z := positive c m
  rw [active,decide_eq_decide]
  omega

theorem actual (h : fits K M w) (e : i+gap c m=delay M) :
    let a := bank K M c
    let x := runBank K M c w
    let t := contactAt K i
    let d := reportAt K M c i
    run x t (site K M c a t 9729)=active w m ∧
    run x d (site K M c a d (port c a-1))=(!(c.run (active w m))) := by
  have g := Controller.running (launch c (bank K M c) h) (Nat.le_add_right _ _)
    (room c) e (widthOK K M c)
  rw [test e,changeAt] at g
  have y := Rearm.pulse_first g.2.2 1 (by unfold code;simp)
  rw [Nat.mul_one,←Ruler.add,←Ruler.add,Nat.add_assoc,
    show decide (1=code false (c.run (active w m)).toNat)=(!(c.run (active w m))) by
      cases c.run (active w m) <;> decide] at y
  dsimp only
  rw [runBank,read,read,contactAt,Ruler.add]
  refine ⟨g.2.1,?_⟩
  rw [show -↑(port c (bank K M c)-1:Nat)=1-↑(2+c.width (bank K M c):Nat) by
    unfold port;omega,reportAt,contactAt]
  simpa only [Nat.add_assoc] using y

theorem culminates (c : Controller) (h : fits K M w) (t : Nat) :
    detector.fires (run (runBank K M c w) t) ↔
      t=alarmDate K M c (bank K M c) ∧ c.run (live w)=false := by
  rw [runBank,alarm c _ h,changeAt]
  cases c.run (live w) <;> simp

theorem train (c : Controller) (w : List Bool) (N : Nat) :
    ∃M, fits 0 M w ∧
      (∀t,detector.fires (run (runBank 0 M c w) t) ↔
        t=alarmDate 0 M c (bank 0 M c) ∧ c.run (live w)=false) ∧
      ∀m≤N, ∃i,i+gap c m=delay M ∧
        let a := bank 0 M c
        let x := runBank 0 M c w
        let t := contactAt 0 i
        let d := reportAt 0 M c i
        run x t (site 0 M c a t 9729)=active w m ∧
        run x d (site 0 M c a d (port c a-1))=(!(c.run (active w m))) := by
  let M := gap c N+w.length
  have h : fits 0 M w := by unfold fits M;omega
  refine ⟨M,h,culminates c h,fun m l => ?_⟩
  have y : gap c m≤gap c N :=
    Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left _ l)
  have f : ∃i,i+gap c m=delay M := ⟨delay M-gap c m,by unfold delay M;omega⟩
  obtain ⟨i,g⟩ := f
  exact ⟨i,g,actual h g⟩

end Adjust.Quarter.Duet.Bridge.Launch
end Rule30.LampStop.Carrier29.Rim
