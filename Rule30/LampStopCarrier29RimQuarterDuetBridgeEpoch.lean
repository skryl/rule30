import Rule30.LampStopCarrier29RimQuarterDuetBridgeReissue

/-! Each interval of a scaled countdown includes a full conditional
assignment. The same finite bank reads every test, including the zero
test. Scaling is exponential in the fixed bank width. -/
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

namespace Adjust.Quarter.Duet.Bridge
namespace Epoch
open Rearm (Machine)

def scale (a : Bank) := 2*2^(Reissue.width a [])
def cycleTime (a : Bank) := 464*scale a
def start (d : Bool) (a : Bank) (j : Nat) := base d+cycleTime a*j
def address (n : Nat) (a : Bank) := n+span a

variable {x : Row} {n r j : Nat} {b d : Bool} {s : RingScan.Tape} {a : Bank}

theorem fits (a : Bank) :
    8+cost a+29*(16*a.length+1)+4<cycleTime a := by
  have f : ∀u : Nat,u+1≤2^u := by
    intro u
    induction u with
    | zero => decide
    | succ u ih => rw [Nat.pow_succ];omega
  have g := f (Reissue.width a [])
  unfold cycleTime scale cost
  unfold Reissue.width at *
  omega

theorem conversion (a : Bank) (j : Nat) : Reissue.due a [] 0 j=scale a*j := by
  rw [Reissue.due,Nat.add_zero,Period.roundsAt,scale,Nat.mul_assoc]

theorem date (d : Bool) (a : Bank) (j : Nat) :
    base d+Reissue.contact a [] 0 j=start d a j+8 := by
  rw [Reissue.contact,conversion,start,cycleTime,Nat.mul_assoc,←Nat.add_assoc]

theorem phase (a : Bank) :
    0<scale a := Nat.mul_pos (by decide) (Nat.pow_pos (by decide))

theorem test (a : Bank) (r j : Nat) :
    decide (Reissue.due a [] 0 j<scale a*r)=decide (j<r) := by
  rw [conversion,decide_eq_decide,Nat.mul_lt_mul_left (phase a)]

theorem available (a : Bank) (l : j≤r) : Reissue.due a [] 0 j≤scale a*r := by
  rw [conversion]
  exact Nat.mul_le_mul_left _ l

/-- At every checkpoint the countdown still has its full residual
duration and the branch-dependent new count is a physical Arrival. -/
theorem loop (h : Machine x n (code d (scale a*r)) (place d a s)) (l : j≤r) :
    let t := start d a j
    Cue (frame x t) (n+9717) (scale a*(r-j)) (!d) true (Sensor.state false) ∧
    frame x (t+8) (-↑(n+9727:Nat))=decide (j<r) ∧
    Arrival (frame x (t+8+cost a)) (address n a) 0
      (29*code false (Return.tally (decide (j<r)) a)) := by
  have c := Temporal h l
  have f := Reissue.delayed (p:=[]) h j 0 (available a l)
  dsimp only at f
  rw [date,test] at f
  exact ⟨c,f.1,f.2.live⟩
where
  Temporal (g : Machine x n (code d (scale a*r)) (place d a s)) (u : j≤r) :
      Cue (frame x (start d a j)) (n+9717)
        (scale a*(r-j)) (!d) true (Sensor.state false) := by
    have f := Tap.ahead (mounted g).working (available a u)
    change Tap.Working (frame (frame x (base d)) (464*Reissue.due a [] 0 j))
      (n+9717) (scale a*r-Reissue.due a [] 0 j) (!d) at f
    rw [conversion,←Nat.mul_sub,←Ruler.add,←Nat.mul_assoc] at f
    exact f

def identity : Bank := [(true,false)]

theorem one (b : Bool) : Return.tally b identity=b.toNat := by
  cases b <;> rfl

theorem register (h : Machine x n (code d (scale identity*r)) (place d identity s))
    (l : j≤r) :
    let t := start d identity j
    frame x (t+8+cost identity+29) (1-↑(address n identity))=decide (j=r) := by
  have g := (loop h l).2.2
  rw [one] at g
  have e := Rearm.pulse_first g 1 (by unfold code;simp)
  rw [←Ruler.add,Nat.mul_one] at e
  by_cases z : j=r
  · rw [decide_eq_false (by omega : ¬j<r)] at e
    rw [decide_eq_true z]
    exact e
  rw [decide_eq_true (by omega : j<r)] at e
  rw [decide_eq_false z]
  exact e

end Epoch
end Adjust.Quarter.Duet.Bridge
end Rule30.LampStop.Carrier29.Rim
