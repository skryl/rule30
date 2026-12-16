import Rule30.WatchHeadCanalSoloExactCode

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

def depth := match k%8 with
  | 2 => 12
  | 4 => 12
  | 6 => 24
  | _ => 0

def fraction := 2^(TrackSingleton.place k-depth k)
def fine := q.P*(2^(3*k)*fraction k)

theorem divide : fine q k*2^depth k=Trident.quarter q k := by
  have a : depth k≤TrackSingleton.place k := by
    unfold depth TrackSingleton.place TrackSingleton.ahead
    rcases show k%8=0 ∨ k%8=1 ∨ k%8=2 ∨ k%8=3 ∨ k%8=4 ∨ k%8=5 ∨ k%8=6 ∨ k%8=7 by omega with
      h|h|h|h|h|h|h|h <;> rw [h] <;> decide
  rw [fine,fraction,Nat.mul_assoc,Nat.mul_assoc,←Nat.pow_add,Nat.sub_add_cancel a,
    Trident.quarter,Trident.width,Nat.pow_add]

def phase (o : Nat) := spot (Trident.trace q k) (Trident.quarter q k) (fine q k)
  (o+(3*k+TrackSingleton.place k)) (depth k)
def sign (o : Nat) := polarity (Trident.trace q k) (phase q k o)
def delay (o : Nat) := phase q k o+4*Trident.quarter q k*Trident.laps q k-Tandem.anchor q k
def date (o : Nat) (P w : Word) := TrackSingleton.tick q P w k+delay q k o

theorem ready {o : Nat} (p : q.P=2^o) :
    phase q k o<5*Trident.quarter q k ∧
    Ready (Trident.trace q k) (Trident.quarter q k) (fine q k) (phase q k o) := by
  have r : Trident.quarter q k=2^(o+(3*k+TrackSingleton.place k)) := by
    rw [Trident.quarter,Trident.width,p,←Nat.pow_add]
  exact calibration _ _ _ (Trident.turn q k) r (divide q k)

theorem duration {o : Nat} (p : q.P=2^o) :
    0<delay q k o ∧ delay q k o<9*Trident.quarter q k := by
  have r := (ready q k p).1
  have a := Trident.rounds q k
  unfold delay
  omega

theorem window {o : Nat} (p : q.P=2^o) (P w : Word) (l : TrackBeacon.queue P w k≠[]) :
    TrackSingleton.tick q P w k<date q k o P w ∧
      date q k o P w+1<TrackSingleton.tick q P w (k+1) := by
  have u := duration q k p
  have y := Trident.positive q k
  have a := Tandem.gap q k P w l
  have f : Trident.quarter q k*64≤q.P*2^(3*k+96) := by
    rw [Trident.quarter,Trident.width,Nat.mul_assoc,show 64=2^6 by decide,←Nat.pow_add]
    have t := TrackSingleton.layout k
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (by omega))
  unfold date
  omega

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Solo.Exact
