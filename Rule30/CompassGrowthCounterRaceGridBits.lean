import Rule30.CompassGrowthCounterRaceGrid

/-!
The outward samples are the actual upper wave even though
the western timer has been running from tick zero. Only the
observed sites must lie ahead of its rightmost discrepancy.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.Grid
open Rebound (Front scan pin digit)

def spot (x i : Nat) := east x+Rebound.out i
def reach (x m i : Nat) : Int := 858*(↑(quote x m):Int)-858*↑i-1
def backTime (m i : Nat) := 286*m+24+858*i

variable {b : Board} {x m i t k : Nat}

theorem Room.entry (a : Room b x m) :
    b.atTick (b.date x m) (east x+14)=false := by
  have l := a.active
  have g := a.front 0
  rw [←Nat.add_zero (b.date x m),a.raw _ (by decide),g.stock _ (by omega)]
  decide

theorem Room.start (a : Room b 0 m) : b.atTick (b.date 0 m+25) 2=true := by
  have h := a.raw (t:=25) 2 (by decide)
  rw [show east 0+2=2 by rfl] at h
  rw [h,(a.front _).first,decide_eq_true (Nat.ne_of_gt a.active)]

theorem Room.test (a : Room b x m) (l : i≤m) :
    b.atTick (b.date x m+scan i) (spot x i+29)=decide (i=m) := by
  rw [spot,Int.add_assoc,Rebound.outPin,a.raw _ (by unfold scan pin;omega)]
  exact (a.front _).test l

theorem Room.written (a : Room b x m) (l : i<m) :
    b.atTick (b.date x m+scan i+1) (spot x i+1+29)=true := by
  have h : b.atTick (b.date x m+scan i) (spot x i+29+1)=true := by
    rw [spot,Int.add_assoc (east x),Rebound.outPin,Int.add_assoc,
        a.raw _ (by unfold scan pin;omega),(a.front _).prefix l _ (by decide)]
    decide
  rw [←Board.later,show spot x i+1+29=spot x i+29+1 by omega,run,run,step,
    Int.add_sub_cancel,a.test (Nat.le_of_lt l),decide_eq_false (Nat.ne_of_lt l),h]
  rfl

theorem updated (x i : Nat) : spot x i+286=spot x (i+1) := by
  rw [spot,Int.add_assoc,Rebound.outStep];rfl

theorem Room.next (a : Room b x m) (e : digit m=0) :
    b.date x m+backTime m (quote x m)+1=b.date 0 (quote x m)+25 := by
  have l := a.bound
  have g : m%3=0 := congrArg Fin.val e
  unfold Board.date backTime quote
  omega

theorem turnAt (x m : Nat) (e : digit m=0) : spot x m+17=reach x m 0 := by
  have g : m%3=0 := congrArg Fin.val e
  unfold spot east Rebound.out reach quote
  omega

theorem meet (x m i : Nat) : reach x m i= -1 ↔ i=quote x m := by
  unfold reach
  omega

theorem Room.before (a : Room b x m) (l : i≤m) :
    b.date x m+scan i+17≤b.alarm := by
  have p := a.active
  have u := a.bound
  unfold Board.date Board.alarm scan
  omega

theorem Room.after (a : Room b x m) (l : i≤quote x m) :
    b.date x m+backTime m i+1≤b.alarm := by
  have u := a.bound
  unfold Board.date Board.alarm backTime
  unfold quote at l
  omega

end Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.Grid
