import Rule30.LampStopCarrier29RearmEdit

/-! Propagate a single generated flag change through every remaining command on the fixed-exterior board. -/
namespace Rule30.LampStop.Carrier29.Rearm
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

def stage (w : List Bool) (u v : List Op) := frame (row w (u++v)) (startAt w u)

theorem span_append (u v : List Op) : span (u++v)=span u+span v := by
  induction u with
  | nil => simp [span]
  | cons a u ih => rw [List.cons_append,span,span,ih,Nat.add_assoc]

theorem agree (w : List Bool) (u v : List Op) :
    ∀j≥(1:Int)-↑(cutAt w u+span v:Nat),
      stage w u v j=frame (source w (u++v)) (startAt w u) j := by
  apply Ruler.same
  intro j l
  exact if_neg (by unfold cutAt at *;rw [span_append];omega)

theorem probe (w : List Bool) (u v : List Op) (b : Bool) (op : Fan.Op) :
    frame (stage w u (.read b::v)) (Fan.age op) (Fan.site (cutAt w u) op)=
      Fan.gate op (decide (eval u (w.count true)=0)) b := by
  have a := aligned w u (.read b::v)
  rw [pack] at a
  have f := a.peek 0 (Nat.zero_le _) op
  rw [show (29:Nat)*0=0 by decide,Nat.zero_add,
      show decide (0=eval u (w.count true))=decide (eval u (w.count true)=0) by simp [eq_comm]] at f
  have e := Fan.bounds op
  rw [Ruler.same (agree w u (.read b::v)) _ _ (by
    rw [span,Op.span];unfold Fan.site;omega)]
  exact f

theorem flag (w : List Bool) (u v : List Op) (b : Bool) :
    frame (stage w u (.add b::v)) 156 (-↑(cutAt w u+230:Nat))=
      decide (0<eval u (w.count true)+b.toNat) := by
  have a := aligned w u (.add b::v)
  rw [pack] at a
  rw [Ruler.same (agree w u (.add b::v)) _ _ (by rw [span,Op.span];omega)]
  exact a.flag

def edited (w : List Bool) (u : List Op) (d : Bool) (v : List Op) :=
  Edit.raised (stage w u (.add false::.reset d::v)) (cutAt w u)

theorem trace (w : List Bool) (u : List Op) (d : Bool) (v z : List Op)
    (l : eval u (w.count true)=0) :
    Arrival (frame (edited w u d (v++z)) (332+cost d+ticks v))
      (cutAt w u+715+width d+span v) 0 (29*eval v (!d).toNat) := by
  have a := aligned w u (.add false::.reset d::(v++z))
  rw [l,pack,pack,concat] at a
  have g := Machine.run v (intervention a).2.2.2
  apply Meter.same g.live
  rw [Ruler.add _ (332+cost d)]
  apply Ruler.same
  apply Ruler.same
  intro j h
  unfold edited Edit.raised Quad.Pulse.Beat.Toggle.Meet.force
  have e := agree w u (.add false::.reset d::(v++z))
  rw [Ruler.same e _ j (by rw [span,span,span_append,Op.span,Op.span];omega)]

end Rule30.LampStop.Carrier29.Rearm
