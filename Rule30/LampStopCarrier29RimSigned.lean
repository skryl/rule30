import Rule30.LampStopCarrier29RimSite
import Rule30.LampStopCarrier29PairSenseTrace

/-! A raw bit that appears at the first untimed event can report an arbitrary counter
program, or control which of two fresh banks supplies the final unbounded delay. -/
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
set_option maxHeartbeats 35000000
set_option exponentiation.threshold 2048

namespace Output
open Rearm.Select (join basic)

def row (w : List Bool) (u : Script) :=
  receiver (program w u) (cut w u) (time w u)

theorem computed {w : List Bool} {u : Script} {k : Nat} {b : Bool}
    (h : value w u=70*k+b.toNat) :
    First (row w u) (deadline (time w u) k) (b ^^ odd k) := by
  have g := deliver w u
  rw [h] at g
  exact measured g

theorem timed {w : List Bool} {u : Script} {b : Bool} (h : value w u=b.toNat) :
    First (row w u) (deadline (time w u) 0) b := by
  have e := computed (k:=0) (b:=b) (w:=w) (u:=u) (by rw [h];omega)
  rw [show odd 0=false by decide,Bool.xor_false] at e
  exact e

def flag (u : Script) (d : Bool) := join u (basic (.reset d))

theorem signed (w : List Bool) (u : Script) (d : Bool) :
    First (row w (flag u d)) (deadline (time w (flag u d)) 0) (d ^^ decide (0<value w u)) :=
  timed rfl

namespace Route
open Pair.Twist (Command)
open Pair.Twist.Sense (bank choose)

def inflate (v : List Command) := (List.replicate 35 v).flatten

theorem weight (v : List Command) (d : Bool) :
    Pair.Twist.Sense.result d (inflate v)=35*Pair.Twist.Sense.result d v := by
  have g (i : Nat) : Pair.Twist.Sense.result d (List.replicate i v).flatten=i*Pair.Twist.Sense.result d v := by
    induction i with
    | zero => simp [Pair.Twist.Sense.result]
    | succ i ih =>
      rw [List.replicate_succ,List.flatten_cons,Pair.Twist.Sense.result,List.map_append,
        List.count_append,←Pair.Twist.Sense.result,←Pair.Twist.Sense.result,ih,Nat.succ_mul,Nat.add_comm]
  exact g 35

def bundle (u : Script) (v : List Command) (b : Bool) :=
  join u (join (bank (inflate v)) (basic (.add b)))

def selected (w : List Bool) (u : Script) := decide (0<value w u)

theorem action (w : List Bool) (u : Script) (v : List Command) (b : Bool) :
    value w (bundle u v b)=70*Pair.Twist.Sense.result (selected w u) v+b.toNat := by
  change 2*Pair.Twist.Sense.result (selected w u) (inflate v)+b.toNat=_
  rw [weight]
  omega

theorem chosen (w : List Bool) (u : Script) (v : List Command) (b : Bool) :
    First (row w (bundle u v b)) (deadline (time w (bundle u v b)) (Pair.Twist.Sense.result (selected w u) v))
      (b ^^ odd (Pair.Twist.Sense.result (selected w u) v)) := computed (action w u v b)

end Route
end Output
end Rule30.LampStop.Carrier29.Rim
