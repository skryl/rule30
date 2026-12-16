import Rule30.CyclicScanShuttleRewrite

/-! A 13,065-tick stationary step computes any function of the two
live bits. The first answer occupies the letter slot inside a literal
three-cell word 164 ticks in. Both answers return to sites 10 and 6. -/
namespace Rule30.CyclicScan.Shuttle.Dual
open ForwardLoom.Braid HiddenTile
open Two.Feedback Two.Feedback.Control
open Twin (Bits Update after)
open Routing (Op)
open Routing.Op (LeftEq Pins preserve readied)
open Packet (Has)
open Plan.Packed (pack pack_lt pack_bit join)
set_option Elab.async false

def select (f : Update) (i : Five.State) := tag (f (Twin.unpack i))
def device (f : Update) := Five.Device.map (select f)
def plate (f : Update) (y : Row) :=
  Twin.enter.load (Dense.load (device f).tape (socket (wire y)))

def period := 13065
def hit (x : Row) := after x 164 (-73)

theorem cost (f : Update) : (device f).tape.length=10 := Five.Device.cost_map _

variable {x y : Row} {f : Update} {z : Bits} {n : Nat}

theorem plateSame (f : Update) (h : Pins x n y) : Pins (plate f x) (period+n) (plate f y) := by
  have a := Routing.Op.preserve Twin.enterSafe (Dense.pins (device f).safe
    (socketSame (Routing.Op.preserve riseSafe (flightSame 95 (Routing.Op.preserve landSafe h)))))
  rw [cost,show Twin.enter.width=25 by rfl,show rise.width=30 by rfl,show land.width=21 by rfl,
    show 25+(19*10+(22+(30+(advance 95+(21+n)))))=period+n by unfold advance period;omega] at a
  exact a

theorem finish (h : Five.Held x (Dense.load (device f).tape y) (Twin.take z)) :
    Five.Held (after x 130 (-60)) y (tag (f z)) := by
  have g := (device f).run h
  rw [cost,show (device f).action=select f from Five.Device.apply_map _,select,
    show Twin.unpack (Twin.take z)=z by exact Twin.restore z.1 z.2] at g
  have e : Recurrent.frame x 10=after x 130 (-60) := by
    funext i
    rw [Recurrent.frame,after,view]
    congr 1 <;> omega
  rwa [e] at g

theorem outlet (h : Twin.Station x (plate f y) z) : Written (hit x) (wire y) (f z) := by
  have t := Twin.gather (y:=Dense.load (device f).tape (socket (wire y))) h.1 h.2
  have v := write (z:=f z) (y:=wire y) (finish (f:=f) (z:=z) t)
  rw [Twin.combine,Twin.combine] at v
  exact v

theorem endRow (x : Row) : back (view x (-73))=run x 12901 := by
  funext i
  rw [back,after,view_run,view,view]
  congr 1
  omega

theorem returns (h : Twin.Station x (plate f y) z) : Twin.Station (run x period) y (f z) := by
  have g := (outlet h).forward
  rw [hit,after,endRow,←run_add] at g
  exact g

theorem assign (h : Twin.Station x (plate f y) z) (b : (f z).2=false) (full : Bool) :
    Twin.Station (run (editAt (run x 164) (-73) full) 12901) y (!(f z).1,false) := by
  have u : Written (hit x) (wire y) ((f z).1,false) := by rw [←b];exact outlet h
  have g := u.changed full
  have e : editAt (hit x) 0 full=view (editAt (run x 164) (-73) full) (-73) := by
    funext i
    simp only [editAt,hit,after,view,
      show (-73:Int)+i= -73 ↔ i=0 by omega,show (-73:Int)+i= -73+2 ↔ i=0+2 by omega]
  rwa [e,endRow] at g

def card (f : Update) : Card where
  ticks := period
  positive := by decide
  transform := f
  load := plate f
  pins := plateSame f
  returns := returns

end Rule30.CyclicScan.Shuttle.Dual
