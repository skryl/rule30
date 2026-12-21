import Rule30.LampStopCarrier29RimQuarterDuetBridgeRings
import Rule30.LampStopCarrier29RimQuarterDuetBridgeQGate
import Rule30.LampStopCarrier29RimQuarterDuetBridgeNandBank

/-! No appointment. At any return of the finite aperture,
the raw test passes through the first NAND, a full program and a
paired command bank. In particular this works at the actual departure
when the old count uses a scale exponential in that aperture. No
information about the number of return epochs enters the stock. -/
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

namespace Adjust.Quarter.Duet.Bridge.Rings.Free
open Rearm (West)
open Binary.Double (one)
open Binary.Nand (setup widthAt date tally)
open Rapid (bit)

def rounds (h k i : Nat) := 2^(h+k)*i
def atTime (h k i : Nat) := 29*rounds h k i
def next (h k i : Nat) (ds : List Bool) (q : Bank) := atTime h k i+2+Binary.Nand.date ds q
def need (ds : List Bool) (q : Bank) (u : Nat) := 4+widthAt ds q+u
def contact (b : Bool) (ds : List Bool) (q : Bank) (s : RingScan.Tape) :=
  Q.load b (setup ds q s)

variable {x : Row} {n r j h k i u : Nat} {s : RingScan.Tape}
  {b : Bool} {ds : List Bool} {q : Bank}

theorem here (e : West x n=contact b ds q s) :
    Rearm.Machine (frame x (2+Binary.Nand.date ds q)) (n+4+widthAt ds q)
      (Bridge.code false (Binary.Nand.tally ds q (one (bit x n) b))) s := by
  obtain ⟨v,w⟩ := Q.launch (b:=b) (s:=setup ds q s) e
  rw [Ruler.add,←v]
  exact Binary.Nand.run w

theorem limited (e : Agree (West x n) (contact b ds q s) (need ds q u)) :
    Partial (frame x (2+Binary.Nand.date ds q)) (n+4+widthAt ds q)
      (Bridge.code false (Binary.Nand.tally ds q (one (bit x n) b))) s u := by
  have g := here (b:=b) (ds:=ds) (q:=q) (completed x n (contact b ds q s))
  have y : bit (complete x n (contact b ds q s)) n=bit x n := by
    rw [Rapid.bit,Rapid.bit,complete,if_neg (by omega)]
  rw [y] at g
  refine restrict ?_ g
  rw [show n+4+widthAt ds q+u=n+need ds q u by unfold need;omega]
  exact localCopy e

theorem restores (g : Arrival x n 0 (29*r)) (l : k<2^h) (a : rounds h k i≤r) :
    Agree (West (frame x (atTime h k i)) n) (West x n) (2*k) := by
  apply Cycles.restored (q:=Carrier29.clock) (fun t => clock_congr (by omega)) l i
  intro t z
  have e := g.prior t (Nat.lt_of_lt_of_le z (Nat.mul_le_mul_left 29 a))
  simpa only [Nat.zero_add] using e

theorem launches (g : Partial x n r (contact b ds q s) (2*k)) (l : k<2^h)
    (a : rounds h k i≤r) (f : need ds q u≤2*k) :
    let t := atTime h k i
    let d := decide (rounds h k i=r)
    bit (frame x t) n=d ∧ bit (frame x (t+2)) (n+4)=one d b ∧
    Partial (frame x (next h k i ds q)) (n+4+widthAt ds q)
      (Bridge.code false (Binary.Nand.tally ds q (one d b))) s u := by
  have y := restores g.live l a
  have e : Agree (West (frame x (atTime h k i)) n) (contact b ds q s) (need ds q u) := by
    intro j z
    have m := Nat.lt_of_lt_of_le z f
    exact (y _ m).trans (g.west _ m)
  have v : Strip x n 4 (Q.code b) := by
    intro j z
    rw [g.west j (by unfold need at f;omega),contact,Q.load,Rearm.prep,Rec.concat,if_pos z]
  have p := (Q.periodic g.live v a).2
  refine ⟨p.1,p.2,?_⟩
  have d := limited e
  have p₁ := p.1
  change bit (frame x (atTime h k i)) n=decide (rounds h k i=r) at p₁
  rw [←Ruler.add,p₁,←Nat.add_assoc] at d
  exact d

theorem released (g : Partial x n (rounds h k r) (contact b ds q s) (2*k)) (l : k<2^h)
    (z : i≤r) (f : need ds q u≤2*k) :
    let t := atTime h k i
    let d := decide (i=r)
    bit (frame x t) n=d ∧ bit (frame x (t+2)) (n+4)=one d b ∧
    Partial (frame x (next h k i ds q)) (n+4+widthAt ds q)
      (Bridge.code false (Binary.Nand.tally ds q (one d b))) s u := by
  have e := launches (i:=i) g l (Nat.mul_le_mul_left _ z) f
  dsimp only at e
  have a : decide (rounds h k i=rounds h k r)=decide (i=r) := by
    rw [decide_eq_decide]
    exact Nat.mul_left_cancel_iff (Nat.two_pow_pos _)
  rw [a] at e
  exact e

end Adjust.Quarter.Duet.Bridge.Rings.Free
end Rule30.LampStop.Carrier29.Rim
