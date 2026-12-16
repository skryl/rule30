import Rule30.MovingReelRetry

/-! Return the retained state to the fixed sender at site 8.
One round always takes 13,367 ticks, including the 17-tick
sender and receiver interaction. -/
namespace Rule30.MovingReel
namespace Retry
open CyclicScan ForwardLoom.Braid Two.Feedback Two.Feedback.Control
open HiddenTile
open Routing.Op (LeftEq Pins preserve)

def speed := 13367
def east (y : Row) := Shuttle.flight 120 (settle.load (Retry.load y))
def go (y : Row) := Shuttle.Dual.rise.load (Holly.load spins (east y))
def pipeline (y : Row) :=
  Dense.load (Shuttle.Dual.device (MovingReel.table Retry.table)).tape (Shuttle.socket (go y))
def unit (y : Row) := collect (pipeline y)

structure Trip (x y : Row) (i : Retry) : Prop where
  base : LeftEq x (unit y)
  data : i.readout.placed x

variable {i : Retry} {x y : Row} {n : Nat}

theorem go.same (h : Pins x n y) : Pins (go x) (13110+n) (go y) := by
  have a := Shuttle.flightSame 120 (preserve settle.safe (Retry.loadSame h))
  have c : Pins (Holly.load spins (east x)) (38+(Shuttle.advance 120+(15+(25+n))))
      (Holly.load spins (east y)) := by
    intro j u q
    apply Holly.Home.loadSame _ q
    intro r f g
    change j+19*↑(2:Nat)≤r at f
    exact a _ (by change -((Shuttle.advance 120+(15+(25+n)):Nat):Int)≤r;omega) g
  have u := preserve Shuttle.Dual.riseSafe c
  rw [show Shuttle.Dual.rise.width=30 by rfl,
    show 30+(38+(Shuttle.advance 120+(15+(25+n))))=13110+n by unfold Shuttle.advance;omega] at u
  exact u

theorem unit.same (h : Pins x n y) : Pins (unit x) (speed+n) (unit y) := by
  have g := preserve (device.safe false) (preserve promote.safe
    (Dense.pins (Shuttle.Dual.device (MovingReel.table Retry.table)).safe
      (Shuttle.socketSame (go.same h))))
  rw [Shuttle.Dual.cost,show promote.width=23 by rfl,show (device false).width=22 by rfl,
    show 22+(23+(19*10+(22+(13110+n))))=speed+n by unfold speed;omega] at g
  exact g

theorem Trip.flyingWord (h : Trip x y i) :
    Holly.Held (Twin.after x 216 (-109)) (east y)
      (departure (Retry.table i.readout.tally)) := by
  obtain ⟨_,b⟩ := Register.collect (y:=pipeline y) h.data h.base
  have c := Shuttle.Dual.finish (f:=MovingReel.table Retry.table) (z:=i.readout.tally)
    (y:=Shuttle.socket (go y)) b
  have d := Shuttle.Dual.write (z:=MovingReel.table Retry.table i.readout.tally) (y:=go y) c
  rw [Twin.combine,Twin.combine] at d
  let w := Twin.after x 172 (-85)
  have a := Shuttle.Dual.Written.start (y:=Holly.load spins (east y))
      (x:=w) (z:=MovingReel.table Retry.table i.readout.tally) d
  have u := Holly.Held.step (a:=spins) (y:=east y) a
  have e : Recurrent.frame (Twin.after w 18 (-12)) (Holly.cost spins)=
      Twin.after (Twin.after w 18 (-12)) 26 (-12) := by
    funext j
    rw [Recurrent.frame,Twin.after,Twin.after,view,show Holly.cost spins=2 by rfl]
    congr 1 <;> omega
  rw [e,Twin.combine] at u
  unfold w at u
  rw [Twin.combine] at u
  exact u

theorem Trip.remade (h : Trip x y i) :
    Dispatch (Twin.after x 13350 8) y i.next := by
  have a := Shuttle.fly (d:=120) (y:=settle.load (Retry.load y)) h.flyingWord
  have b := settle.land (z:=Retry.table i.readout.tally) (y:=Retry.load y) a
  rw [Twin.combine,Twin.combine] at b
  exact ⟨b.1,by rw [←i.returns];exact b.2⟩

theorem Trip.arrives (h : Trip x y i) :
    Arrival (Twin.after x 13363 2) y i.next := by
  have a := h.remade.sent
  rw [Twin.combine] at a
  exact a

theorem Trip.returns (h : Trip x y i) :
    LeftEq (run x speed) y ∧ i.next.readout.placed (run x speed) := by
  have a := h.arrives.taken
  rw [Twin.combine,show Twin.after x (13363+4) (2+ -2)=run x speed by
    funext j;rw [Twin.after,view,show (2:Int)+ -2+j=j by omega];rfl] at a
  exact a

end Retry
end Rule30.MovingReel
