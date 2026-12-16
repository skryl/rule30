import Rule30.CyclicScanShuttleLink

/-! The same 164-tick outlet as the terminal sender. An adjustable flight
returns early, late and quiet to the original pair or to a new station. -/
namespace Rule30.CyclicScan.Shuttle
open ForwardLoom.Braid HiddenTile
open Two.Feedback Two.Feedback.Control
open Twin (Bits Update after)
open Routing (Op)
open Routing.Op (LeftEq Pins preserve readied)
open Packet (Has)
open Plan.Packed (pack pack_lt pack_bit join)
open HiddenTile.Holly.Home
set_option Elab.async false

variable {x y : Row} {n k d : Nat} {z : Bits}

def advance (d : Nat) := 11922+9*d

theorem flightSame (d : Nat) (h : Pins x n y) :
    Pins (flight d x) (advance d+n) (flight d y) := by
  intro j l u
  rw [flight,Nine.issue,Nine.issue,Nine.Launch,Nine.Launch]
  apply batchSame Nine.send Nine.outgoing u
  intro w p _
  change j+19*↑(19:Nat)≤w at p
  rw [cold,cold]
  split
  · apply Birch.sameUnder _ _ _ _ (by omega)
    intro i a b
    rw [Fir.view,Fir.view]
    apply Nine.armSame (span d)
    intro r c q
    apply batchSame (Nine.landing false) (Nine.landing.safe _) q
    intro v e f
    rw [show (Nine.landing false).length=5 by rfl] at e
    apply h _ _ f
    unfold advance at l
    unfold span at c
    omega
  rfl

def outlet (d : Nat) (y : Row) :=
  Twin.enter.load (Dense.load Trip.device.tape (socket (wire d y)))

theorem outletSame (d : Nat) (h : Pins x n y) :
    Pins (outlet d x) (12191+9*d+n) (outlet d y) := by
  have a := Routing.Op.preserve Twin.enterSafe (Dense.pins Trip.device.safe
    (socketSame (Routing.Op.preserve upSafe (flightSame d (Routing.Op.preserve downSafe h)))))
  rw [Trip.cost,show Twin.enter.width=25 by rfl,show up.width=13 by rfl,show down.width=19 by rfl,
    show 25+(19*10+(22+(13+(advance d+(19+n)))))=12191+9*d+n by unfold advance;omega] at a
  exact a

theorem output (h : Twin.Station x (outlet d y) z) :
    Port (after x 164 (-73)) (wire d y) z := by
  have a := Twin.gather (y:=Dense.load Trip.device.tape (socket (wire d y))) h.1 h.2
  have f := take (z:=z) (y:=wire d y) (Trip.finish (z:=z) a)
  rw [Twin.combine,Twin.combine] at f
  exact f

theorem steer (h : Twin.Station x (outlet d y) z) :
    Twin.Station (after x (12103+10*d) (↑d-88)) y (returned z) := by
  have a := (output h).next
  rw [Twin.combine,show 164+(17+travel d)=12103+10*d by unfold travel span;omega,
    show (-73:Int)+(↑d-15)=↑d-88 by omega] at a
  exact a

end Rule30.CyclicScan.Shuttle
