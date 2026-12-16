import Rule30.WatchHeadCanalSoloTridentClass

namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Solo.Trident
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

variable (q : Clock) (k : Nat) (P w : Word)

theorem track (s : Normal k (TrackBeacon.queue P w k)) (t : Nat) :
    Triple.ray (TrackSingleton.sender q w) (TrackSingleton.rank k)
      (TrackSingleton.tick q P w k+t)=
    Triple.ray q (TrackSingleton.rank k)
      (Tandem.anchor q k+t+quarter q k*sum k (TrackBeacon.queue P w k)) := by
  have y : Ruler.frame (TrackSingleton.sender q w).x (TrackSingleton.tick q P w k)=
      q.row (TrackSingleton.age q k (TrackBeacon.queue P w k)) := by
    have a := TrackSingleton.actual q P w k
    rw [Clock.row,TrackSingleton.senderPeriod,TrackSingleton.date] at a
    exact a
  have u : (TrackSingleton.sender q w).tap (TrackSingleton.rank k)=q.tap (TrackSingleton.rank k) :=
    Queue.Flare.Focus.location q _ _
  rw [Triple.ray,Triple.ray,Ruler.add,y,u,sameBand _ _ q s _ _ (by omega),Clock.row,←Ruler.add,
    Nat.mul_add,←Nat.mul_assoc,Nat.add_right_comm]
  rfl

theorem sample {o : Nat} (h : q.P=2^o) (s : Normal k (TrackBeacon.queue P w k)) :
    let c := TrackSingleton.sender q w
    let i := TrackSingleton.rank k
    let t := date q k P w o
    let m := sum k (TrackBeacon.queue P w k)
    Triple.ray c i t=leading m ∧ Triple.ray c i (t+1)=trailing (polarity q k o) m := by
  dsimp only
  rw [date,track q k P w s,Nat.add_assoc (TrackSingleton.tick q P w k),
    track q k P w s,←Nat.add_assoc (Tandem.anchor q k),Nat.add_right_comm _ 1]
  apply addresses q k h
  have := small k (TrackBeacon.queue P w k)
  omega

theorem timed {o : Nat} (h : q.P=2^o) (s : Normal k (TrackBeacon.queue P w k)) :
    Triple.timed (TrackSingleton.sender q w) (TrackSingleton.rank k) (date q k P w o)=
      selector (polarity q k o) (sum k (TrackBeacon.queue P w k)) := by
  rw [Triple.timed,(sample q k P w h s).1,(sample q k P w h s).2];rfl

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Solo.Trident
