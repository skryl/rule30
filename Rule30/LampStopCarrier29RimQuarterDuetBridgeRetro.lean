import Rule30.LampStopCarrier29RimQuarterDuetBridgeMixedBank
import Rule30.LampStopCarrier29RimQuarterDuetBridgeStation

/-! Count backwards from a single appointed read. No divisibility
condition on the appointment is needed. Each earlier read has the same
working phase and the same required finite portion of the western tape.
The unappointed part of the tape is left unrestricted. -/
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
set_option exponentiation.threshold 20000

namespace Adjust.Quarter.Duet.Bridge.Mixed
open Rearm (Machine West)
open Appointment (prepare)

variable {x : Row} {n r i j h k c m : Nat} {d : Bool} {s : RingScan.Tape}
    {a : Bank} {p : Chain.Program}

theorem prior
    (g : Machine x n (code d r) (arrange d j s)) (l : j≤r)
    (u : 31+k<2^(5+h)) (e : i+rounds h k m=j) :
    Tap.Working (frame x (date d i)) (n+9717) (r-i) (!d) ∧
    Agree (West (frame x (moment d i)) (n+9717+11)) s (2*k) := by
  have t := (initialCue g).wait (j:=i) (by omega)
  have y : Duet.rounds (Sensor.seed false j) i=Sensor.state false := by
    have h : i%2=j%2 := by unfold rounds at e;omega
    exact (show Duet.rounds (Sensor.seed false j) i=Duet.rounds (Sensor.seed false j) j by
      unfold Duet.rounds;rw [h]).trans (Sensor.returnSeed _ _)
  rw [y,←Ruler.add] at t
  have q : Tap.Working (frame x (date d i)) (n+9717) (r-i) (!d) := t
  have v := (returns q u m (by omega)).2
  have z := (contact g l).west
  rw [←Ruler.add x (date d i) (464*rounds h k m),show date d i+464*rounds h k m=date d j by unfold date;omega] at v
  refine ⟨q,?_⟩
  rw [moment,Ruler.add]
  intro j l'
  exact (v j l').symm.trans (congrFun z _)

theorem sameBank
    (g : Machine x n (code d r) (prepare d j a s)) (l : j≤r)
    (u : 31+k<2^(5+h)) (e : i+rounds h k m=j) (v : 1113+31344*a.length≤2*k) :
    let z := frame x (moment d i)
    let active := decide (i<r)
    z (-↑(n+9727:Nat))=active ∧
    ∀edit,Arrival (frame (change z (n+9717) edit) (cost a)) (n+span a)
      0 (29*code false (Return.tally (active ^^ edit) a)) := by
  obtain ⟨q,b⟩ := prior (s:=receiver (Return.body (expand a) s)) g l u e
  have z := (Tap.bits q false).2
  have f : decide (0<r-i)=decide (i<r) := by rw [decide_eq_decide];omega
  rw [Bool.xor_false,f] at z
  dsimp only
  rw [moment,Ruler.add]
  refine ⟨z,fun edit => ?_⟩
  have t := drives q.data (Tap.front q) edit
  rw [f] at t
  have w : Agree (West (change (frame (frame x (date d i)) 8) (n+9717) edit) (n+9717+11))
      (Reissue.body a [] s) (Reissue.width a []+0) := by
    rw [Bridge.west,←Ruler.add]
    exact fun j r => b j (Nat.lt_of_lt_of_le r v)
  have y := (Reissue.localRun (by omega) t w).live
  rw [Reissue.ticks,Chain.time,Nat.add_zero,Reissue.answer,Chain.eval,
    show n+9717+11+Reissue.width a []=n+span a by
      unfold Reissue.width span;rw [Chain.size];omega] at y
  exact y

/-- 32,457 rays, paired and rounded up to 16,229. Nine extra clock
bits leave room for those pairs because 31+16,229 is below 2^14. -/
def step := 2^16239

theorem factor (m : Nat) : rounds 9 16229 m=step*m := by
  rw [rounds,←Nat.mul_assoc,step,show (16239:Nat)=16238+1 by rfl,Nat.pow_succ 2 16238,Nat.mul_comm (2^16238)]

theorem release {M : Nat} {w : List Bool} (g : Release.fits M w)
    (e : i+step*m=Release.delay M) :
    let t := 6+moment true i
    let b := decide (i<Release.count M w)
    frame (Release.raw M w) t (-9729)=b ∧
    ∀edit,Arrival (frame (change (frame (Release.raw M w) t) 9719 edit)
      (cost Epoch.identity)) Release.after 0 (29*code false (b ^^ edit).toNat) := by
  rw [←factor] at e
  have q := sameBank (Release.launch g) (by unfold Release.count;omega)
    (by decide) e (by decide)
  dsimp only at q ⊢
  rw [Ruler.add]
  exact ⟨q.1,fun edit => by rw [←Epoch.one];exact q.2 edit⟩

end Adjust.Quarter.Duet.Bridge.Mixed
end Rule30.LampStop.Carrier29.Rim
