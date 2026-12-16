import Rule30.WatchHeadCanalSoloExactClock

namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Solo.Exact
open Quick.Seven.Library
open Steer (Present)
open Packet (Has)
set_option Elab.async false
set_option maxRecDepth 24000
set_option maxHeartbeats 16000000
open Armed (A B C D F Prefix Live Launch Following Alarm Quiet Check closed beatAt)
open Plan.Packed (join pack pack_bit pack_lt ones)
open Packet (evolve)
open Wait (rawStep roll)
open Packet (agree)
open Fast (Clock)
open TrackBeacon (Word queue tip)
open TrackSingleton (age rank place scale unit adjust pointer goal elapsed tick epoch)
set_option maxHeartbeats 350000
open Trident (Turns Changes cross)
open Trident (quarter trace Normal)
variable (q : Clock) (k : Nat)

variable (u : Word)

def shiftUnits := 2^(3*k)*(TrackSingleton.unit k*(TrackBeacon.tip u).toNat+
  TrackSingleton.pointer k u.length)
def offset := q.P*shiftUnits k u

theorem normal (s : Normal k u) :
    offset q k u=Trident.quarter q k*Trident.sum k u := by
  rw [offset,shiftUnits,Trident.marker _ _ s,Trident.quarter,Trident.width,Nat.pow_add]
  simp only [Trident.sum,TrackSingleton.unit,Nat.mul_add,Nat.mul_assoc]

theorem band (t : Nat) (i : Int) (l : q.tap (TrackSingleton.rank k)≤i) :
    Ruler.frame (q.row (TrackSingleton.age q k u)) t i=
      Ruler.frame (q.row (Tandem.reference q k+shiftUnits k u)) t i := by
  have y : 2^(3*k)*TrackSingleton.low q k u.length (TrackBeacon.tip u)=
      Tandem.reference q k+shiftUnits k u := by
    simp only [TrackSingleton.low,Tandem.reference,shiftUnits,Nat.mul_add,Nat.add_assoc]
  refine Ruler.same (a:=q.tap (TrackSingleton.rank k)) ?_ t _ l
  intro a lo
  rw [TrackSingleton.age,Nat.mul_add,y,TrackSingleton.scale,
    ←Nat.mul_assoc (2^(3*k)) (2^96),←Nat.pow_add]
  have g := (TrackSingleton.layout k).2.1
  exact q.periodic _ _ _ a (Int.lt_of_lt_of_le
    (q.decreasing (by unfold TrackSingleton.rank;omega)) lo)

variable (P w : Word)

theorem track (t : Nat) :
    Triple.ray (TrackSingleton.sender q w) (TrackSingleton.rank k)
      (TrackSingleton.tick q P w k+t)=
    Trident.trace q k (Tandem.anchor q k+t+offset q k (TrackBeacon.queue P w k)) := by
  have y : Ruler.frame (TrackSingleton.sender q w).x (TrackSingleton.tick q P w k)=
      q.row (TrackSingleton.age q k (TrackBeacon.queue P w k)) := by
    have a := TrackSingleton.actual q P w k
    rw [Clock.row,TrackSingleton.senderPeriod,TrackSingleton.date] at a
    exact a
  have r : (TrackSingleton.sender q w).tap (TrackSingleton.rank k)=q.tap (TrackSingleton.rank k) :=
    Queue.Flare.Focus.location q _ _
  rw [Triple.ray,Ruler.add,y,r,band _ _ _ _ _ (by omega),Clock.row,←Ruler.add,
    Nat.mul_add,Nat.add_right_comm]
  rfl

theorem sample (o t : Nat) :
    Triple.ray (TrackSingleton.sender q w) (TrackSingleton.rank k) (date q k o P w+t)=
    Trident.trace q k (phase q k o+offset q k (TrackBeacon.queue P w k)+t) := by
  have a := (Trident.rounds q k).1
  rw [date,Nat.add_assoc,track,←Nat.add_assoc,delay,Nat.add_sub_of_le (by omega)]
  conv => lhs;arg 3;rw [show ∀b,phase q k o+4*Trident.quarter q k*Trident.laps q k+t+b=
    phase q k o+b+t+4*Trident.quarter q k*Trident.laps q k by intro;omega]
  exact Trident.repeats _ _ _ _

private theorem timedAux (c : Clock) (r t : Nat) (f : Nat → Bool) (i : Nat)
    (e : ∀s,Triple.ray c r (t+s)=f (i+s)) :
    Triple.timed c r t=pair f i := by
  have z := e 0
  simp only [Nat.add_zero] at z
  rw [Triple.timed,pair,z,e 1]

theorem timed (o : Nat) :
    Triple.timed (TrackSingleton.sender q w) (TrackSingleton.rank k) (date q k o P w)=
      pair (Trident.trace q k) (phase q k o+offset q k (TrackBeacon.queue P w k)) := timedAux _ _ _ _ _ (sample q k P w o)

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Solo.Exact
