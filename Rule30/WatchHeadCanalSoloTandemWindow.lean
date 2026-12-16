import Rule30.WatchHeadCanalSoloTandemClass

/-! Both calibrated samples fit strictly inside the same live command. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Solo.Tandem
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
open Triple (ray flip adjacent)
open TrackSingleton (age rank place scale unit adjust pointer goal elapsed tick epoch)
open TrackSync (Good payload index words size)
set_option maxHeartbeats 350000

variable (q : Clock) (k : Nat)

theorem cost (n : Nat) (b a : Bool) (v : Word) :
    2^96<TrackSingleton.fee q k n b a v := by
  have x := TrackSingleton.limits q k n b
  have y := TrackSingleton.limits q (k+1) (n-1+v.length) (TrackSingleton.front n a v)
  have g : b.toNat≤1 := by cases b <;> decide
  have z := (TrackSingleton.price q k n b a v).2
  unfold TrackSingleton.scale at *
  omega

theorem span (n : Nat) (b a : Bool) (v : Word) :
    2^(3*k+96)<TrackSingleton.delay q k n b a v := by
  rw [TrackSingleton.delay,Nat.pow_add]
  exact Nat.mul_lt_mul_of_pos_left (Nat.lt_of_lt_of_le (cost q k n b a v)
    (Nat.le_add_right _ _)) (Nat.two_pow_pos _)

variable (P w : Word)

theorem gap (e : TrackBeacon.queue P w k≠[]) :
    TrackSingleton.tick q P w k+q.P*2^(3*k+96)<TrackSingleton.tick q P w (k+1) := by
  rw [TrackSingleton.tick,TrackSingleton.tick,←Nat.mul_add]
  apply Nat.mul_lt_mul_of_pos_left _ q.positive
  have a := TrackSingleton.absolute q P w k
  have z := TrackSingleton.absolute q P w (k+1)
  obtain ⟨b,u,f⟩ := List.exists_cons_of_ne_nil e
  have d := span q k (b::u).length b (TrackBeacon.tip u) (TrackBeacon.put P k b)
  rw [TrackSingleton.date,TrackBeacon.step f,←TrackSingleton.travel q k b] at z
  rw [TrackSingleton.date,f] at a
  omega

def date (c : Bool) := TrackSingleton.tick q P w k+delay q k c

theorem window (e : q.P=2^96) (l : TrackBeacon.queue P w k≠[]) :
    TrackSingleton.tick q P w k<date q k P w false ∧
      date q k P w false<date q k P w true ∧ date q k P w true<TrackSingleton.tick q P w (k+1) := by
  have u := ordering q k e
  have a := gap q k P w l
  have f : half q k*8≤q.P*2^(3*k+96) := by
    rw [half,Nat.mul_assoc,show 8=2^3 by decide,←Nat.pow_add]
    have t := TrackSingleton.layout k
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (by unfold TrackSingleton.rank;omega))
  unfold date
  omega

theorem sample (e : q.P=2^96) {b : Bool}
    (s : Aligned k (TrackBeacon.queue P w k) b) (c : Bool) :
    both (TrackSingleton.sender q w) (TrackSingleton.rank k) (date q k P w c) b c := by
  have t : Ruler.frame (TrackSingleton.sender q w).x (TrackSingleton.tick q P w k)=
      q.row (TrackSingleton.age q k (TrackBeacon.queue P w k)) := by
    have a := TrackSingleton.actual q P w k
    rw [Clock.row,TrackSingleton.senderPeriod,TrackSingleton.date] at a
    exact a
  have u : (TrackSingleton.sender q w).tap (TrackSingleton.rank k)=q.tap (TrackSingleton.rank k) :=
    Queue.Flare.Focus.location q _ _
  rw [both,Triple.ray,east,date,Ruler.add,t,u]
  exact target q e s c

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Solo.Tandem
