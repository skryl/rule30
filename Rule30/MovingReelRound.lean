import Rule30.MovingReelSocket

/-! A stationary Rule 110 step followed by a programmed operation
on its four possible return words. All three next operands occupy
their original sites. -/
namespace Rule30.MovingReel
open CyclicScan ForwardLoom.Braid Two.Feedback Two.Feedback.Control
open HiddenTile
open Routing.Op (LeftEq Pins preserve)

def period := 13270
def table (f : Twin.Update) (z : Twin.Bits) := encodePair (f z)
def route (f : Twin.Update) (y : Row) :=
  Dense.load (Shuttle.Dual.device (table f)).tape (Shuttle.socket (ignition y))
def plate (f : Twin.Update) (y : Row) := collect (route f y)

theorem plate.same (f : Twin.Update) {x y : Row} {n : Nat} (h : Pins x n y) :
    Pins (plate f x) (period+n) (plate f y) := by
  have g := preserve (device.safe false) (preserve promote.safe
    (Dense.pins (Shuttle.Dual.device (table f)).safe (Shuttle.socketSame (ignition.same h))))
  rw [Shuttle.Dual.cost,show promote.width=23 by rfl,show (device false).width=22 by rfl,
    show 22+(23+(19*10+(22+(13013+n))))=period+n by unfold period;omega] at g
  exact g

def Register.advance (s : Register) (f : Twin.Update) : Register := datum (f s.tally)

theorem Register.advance_id (s : Register) : s.advance id=s.next false :=
  (s.next false).identify (s.closed _)

variable {x y : Row} {s : Register} {f : Twin.Update}

structure Prepared (x y : Row) (s : Register) (f : Twin.Update) : Prop where
  base : LeftEq x (plate f y)
  data : s.placed x

theorem Prepared.result (h : Prepared x y s f) :
    run x 14 (-6)=s.answer ∧
    Shuttle.Dual.Written (Twin.after x 172 (-85)) (ignition y) (table f s.tally) := by
  obtain ⟨a,b⟩ := Register.collect (y:=route f y) h.data h.base
  have c := Shuttle.Dual.finish (f:=table f) (z:=s.tally)
    (y:=Shuttle.socket (ignition y)) b
  have d := Shuttle.Dual.write (z:=table f s.tally) (y:=ignition y) c
  rw [Twin.combine,Twin.combine] at d
  exact ⟨a,d⟩

theorem Prepared.send (h : Prepared x y s f) :
    Holly.Held (Twin.after x 216 (-109)) (eastbound y) (departure (f s.tally)) := by
  have u := ignition.fire (z:=f s.tally) (y:=y) h.result.2
  rw [Twin.combine] at u
  exact u

theorem Prepared.returns (h : Prepared x y s f) :
    LeftEq (run x period) y ∧ (s.advance f).placed (run x period) := by
  have a := eastbound.returns (z:=f s.tally) (y:=y) h.send
  rw [Twin.combine,show Twin.after x (216+13054) (-109+109)=run x period by
    funext i;rw [Twin.after,view,show (-109:Int)+109+i=i by omega];rfl] at a
  exact a

theorem Prepared.assigned (h : Prepared x y s f) (v : Register) :
    Prepared (assign x 0 v.a v.b v.c) y v f := by
  constructor
  · intro i l
    rw [assign,if_neg (by omega),if_neg (by omega),if_neg (by omega),h.base _ l]
  have a := rawHolds (assign x 0 v.a v.b v.c)
  simp [assign] at a
  exact a

end Rule30.MovingReel
