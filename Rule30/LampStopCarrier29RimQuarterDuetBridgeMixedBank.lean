import Rule30.LampStopCarrier29RimQuarterDuetBridgeMixed
import Rule30.LampStopCarrier29RimQuarterDuetBridgePrior

/-! Read the appointed bank at every earlier return of the same
finite aperture. The number of dyadic doublings now charges two rays per
step, with a small reserve for the first 29 time slices. -/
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

namespace Adjust.Quarter.Duet.Bridge.Mixed
open Rearm (Machine)
open Appointment (prepare)

variable {x : Row} {n r i j h k c : Nat} {d : Bool} {s : RingScan.Tape}
    {a : Bank} {p : Chain.Program}

theorem earlier
    (g : Machine x n (code d r) (prepare d (rounds h k j) a (Chain.install false p s)))
    (l : rounds h k j≤r) (u : 31+k<2^(5+h)) (v : Reissue.width a p+c≤2*k)
    (f : rounds h k i≤r) :
    let t := moment d (rounds h k i)
    let z := frame x t
    let bit := decide (rounds h k i<r)
    z (-↑(n+9727:Nat))=bit ∧
    ∀edit,Partial (frame (change z (n+9717) edit) (Reissue.ticks a p))
      (n+span a+Chain.size p) (Reissue.answer a p (bit ^^ edit)) s c := by
  have q := Appointment.phases g
  rw [Sensor.seed,Duet.rounds,if_pos (by unfold rounds;omega)] at q
  have e : Tap.Working (frame x (base d)) (n+9717) r (!d) := q
  have w := (Appointment.seated g l).west
  rw [date,Ruler.add] at w
  have y := (returns e u j l).2
  obtain ⟨a',b⟩ := returns e u i f
  have m : decide (0<r-rounds h k i)=decide (rounds h k i<r) := by
    rw [decide_eq_decide]
    omega
  have z := (Tap.bits a' false).2
  rw [Bool.xor_false,m] at z
  dsimp only
  rw [moment,date,Ruler.add,Ruler.add]
  refine ⟨z,fun edit => ?_⟩
  have t := drives a'.data (Tap.front a') edit
  rw [m] at t
  rw [show n+span a+Chain.size p=n+9717+11+Reissue.width a p by unfold span Reissue.width;omega]
  apply Reissue.localRun (by omega) t
  rw [Bridge.west]
  intro m l'
  exact (b m (by omega)).trans ((y m (by omega)).symm.trans (congrFun w _))

theorem earlierBank
    (g : Machine x n (code d r) (prepare d (rounds h k j) a s))
    (l : rounds h k j≤r) (u : 31+k<2^(5+h)) (v : 1113+31344*a.length≤2*k) (f : i<j) :
    let t := moment d (rounds h k i)
    frame x t (-↑(n+9727:Nat))=true ∧
    Arrival (frame x (t+cost a)) (n+span a) 0 (29*code false (Return.tally true a)) := by
  have z : rounds h k i<rounds h k j := by
    apply Nat.mul_lt_mul_of_pos_left _ (by decide)
    exact Nat.mul_lt_mul_of_pos_left f (Nat.two_pow_pos _)
  have y := earlier (p:=[]) (s:=s) (i:=i) (c:=0) g l u v (by omega)
  dsimp only at y
  rw [decide_eq_true (show rounds h k i<r by omega)] at y
  have w := (y.2 false).live
  rw [Reissue.ticks,Chain.time,Nat.add_zero,Reissue.answer,Chain.eval,Chain.size,Nat.add_zero] at w
  dsimp only
  rw [Ruler.add x (moment d (rounds h k i)) (cost a)]
  exact ⟨y.1,w⟩

end Adjust.Quarter.Duet.Bridge.Mixed
end Rule30.LampStop.Carrier29.Rim
