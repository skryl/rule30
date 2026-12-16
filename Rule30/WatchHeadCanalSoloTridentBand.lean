import Rule30.WatchHeadCanalSoloTridentSound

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

variable (q : Clock) (k : Nat)

theorem repeatBand (t i : Nat) (x : Int) (l : q.tap (TrackSingleton.rank k)≤x) :
    Ruler.frame q.x (t+4*quarter q k*i) x=Ruler.frame q.x t x := by
  have a : 4*quarter q k*i=q.P*(0+2^(TrackSingleton.rank k+1)*i) := by
    rw [TrackSingleton.rank,Nat.pow_succ,Nat.pow_succ,Nat.zero_add,←Nat.mul_assoc,
      ←Nat.mul_assoc,←Nat.mul_assoc,quarter,width]
    congr 1;omega
  rw [a,Nat.add_comm,Ruler.add]
  refine Ruler.same (a:=q.tap (TrackSingleton.rank k)) ?_ t _ l
  intro b h
  have g := q.periodic 0 (TrackSingleton.rank k+1) i b (Int.lt_of_lt_of_le
    (q.decreasing (Nat.lt_succ_self _)) h)
  rw [Clock.row,Clock.row,Nat.mul_zero] at g
  rw [g,Ruler.frame];simp [run]

def model (o m s : Nat) (j : Int) :=
  Ruler.frame q.x (spot q k o+quarter q k*m+s) (q.tap (TrackSingleton.rank k)+j)

theorem uniformBand {i j : Nat} (e : TrackSingleton.rank i=TrackSingleton.rank j) (o : Nat) :
    model q i o=model q j o := by
  have a : 3*i+TrackSingleton.place i=3*j+TrackSingleton.place j := Nat.add_right_cancel e
  unfold model spot trace quarter width
  rw [a,e]

variable (P w : Word)

theorem origin (s : Normal k (TrackBeacon.queue P w k)) (t : Nat) (j : Int) (l : 0≤j) :
    let c := TrackSingleton.sender q w
    let i := TrackSingleton.rank k
    Ruler.frame c.x (TrackSingleton.tick q P w k+t) (c.tap i+j)=
      Ruler.frame q.x (Tandem.anchor q k+t+quarter q k*sum k (TrackBeacon.queue P w k))
        (q.tap i+j) := by
  have y : Ruler.frame (TrackSingleton.sender q w).x (TrackSingleton.tick q P w k)=
      q.row (TrackSingleton.age q k (TrackBeacon.queue P w k)) := by
    have a := TrackSingleton.actual q P w k
    rw [Clock.row,TrackSingleton.senderPeriod,TrackSingleton.date] at a
    exact a
  have u : (TrackSingleton.sender q w).tap (TrackSingleton.rank k)=q.tap (TrackSingleton.rank k) :=
    Queue.Flare.Focus.location q _ _
  dsimp only
  rw [Ruler.add,y,u,sameBand _ _ q s _ _ (by omega),Clock.row,←Ruler.add,
    Nat.mul_add,←Nat.mul_assoc,Nat.add_right_comm]
  rfl

theorem full (o : Nat) (s : Normal k (TrackBeacon.queue P w k)) (t : Nat) (j : Int) (l : 0≤j) :
    let c := TrackSingleton.sender q w
    let i := TrackSingleton.rank k
    Ruler.frame c.x (date q k P w o+t) (c.tap i+j)=
      model q k o (sum k (TrackBeacon.queue P w k)) t j := by
  have a := (rounds q k).1
  dsimp only
  rw [date,Nat.add_assoc,origin q k P w s _ j l,←Nat.add_assoc,delay,
    Nat.add_sub_of_le (by omega),model]
  conv => lhs;arg 2;rw [show ∀b,spot q k o+4*quarter q k*laps q k+t+b=
    spot q k o+b+t+4*quarter q k*laps q k by intro;omega]
  rw [repeatBand _ _ _ _ _ (by omega)]

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Solo.Trident
