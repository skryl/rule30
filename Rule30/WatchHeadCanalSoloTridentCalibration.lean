import Rule30.WatchHeadCanalSoloTridentPair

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
def width := 2^(3*k+TrackSingleton.place k)
def quarter := q.P*width k
def trace := Triple.ray q (TrackSingleton.rank k)
def spot (o : Nat) := phase (trace q k) (quarter q k) 0 (o+(3*k+TrackSingleton.place k))
def laps := Tandem.anchor q k/(4*quarter q k)+1
def delay (o : Nat) := spot q k o+4*quarter q k*laps q k-Tandem.anchor q k
def polarity (o : Nat) := trace q k (spot q k o+1)

theorem turn : Turns (trace q k) (quarter q k) := by
  intro t
  have e : q.P*2^(TrackSingleton.rank k)=quarter q k+quarter q k := by
    rw [TrackSingleton.rank,Nat.pow_succ,←Nat.mul_assoc,Nat.mul_two];rfl
  unfold trace
  rw [Nat.add_assoc,←e,Triple.flip]

theorem positive : 0<quarter q k := Nat.mul_pos q.positive (Nat.two_pow_pos _)

theorem repeats (t i : Nat) : trace q k (t+4*quarter q k*i)=trace q k t := by
  induction i with
  | zero => simp
  | succ i ih =>
    have e := turn q k
    rw [Nat.mul_succ,←Nat.add_assoc,
      show t+4*quarter q k*i+4*quarter q k=
      t+4*quarter q k*i+quarter q k+quarter q k+quarter q k+quarter q k by omega,e,e,ih]
    simp

theorem rounds :
    Tandem.anchor q k<4*quarter q k*laps q k ∧
    4*quarter q k*laps q k≤Tandem.anchor q k+4*quarter q k := by
  have a := Nat.mod_add_div (Tandem.anchor q k) (4*quarter q k)
  have e := Nat.mod_lt (Tandem.anchor q k) (show 0<4*quarter q k by have := positive q k;omega)
  rw [laps,Nat.mul_succ];omega

theorem chosen {o : Nat} (h : q.P=2^o) :
    0<delay q k o ∧ delay q k o<8*quarter q k ∧
      Ready (trace q k) (quarter q k) (spot q k o) := by
  have e : quarter q k=2^(o+(3*k+TrackSingleton.place k)) := by
    rw [quarter,width,h,←Nat.pow_add]
  obtain ⟨_,u,p⟩ := calibrated _ _ (turn q k) 0 _ e
  change spot q k o<0+4*quarter q k at u
  have a := rounds q k
  unfold delay
  exact ⟨by omega,by omega,p⟩

theorem uniform {i j : Nat} (e : TrackSingleton.rank i=TrackSingleton.rank j) (o : Nat) :
    polarity q i o=polarity q j o := by
  have a : 3*i+TrackSingleton.place i=3*j+TrackSingleton.place j := Nat.add_right_cancel e
  rw [polarity,polarity,spot,spot,trace,trace,e,a,quarter,quarter,width,width,a]

theorem addresses {o : Nat} (h : q.P=2^o) (m : Nat) (l : m≤3) :
    let t := Tandem.anchor q k+delay q k o+quarter q k*m
    Triple.ray q (TrackSingleton.rank k) t=leading m ∧
      Triple.ray q (TrackSingleton.rank k) (t+1)=trailing (polarity q k o) m := by
  have a := (rounds q k).1
  dsimp only
  rw [delay,Nat.add_sub_of_le (by omega),Nat.add_right_comm (spot q k o),
    Nat.add_right_comm _ _ 1]
  change trace q k _=_ ∧ trace q k _=_
  rw [repeats,repeats]
  exact pairs _ _ (turn q k) (chosen q k h).2.2 m l

variable (P w : Word)

def date (o : Nat) := TrackSingleton.tick q P w k+delay q k o

theorem window {o : Nat} (h : q.P=2^o) (l : TrackBeacon.queue P w k≠[]) :
    TrackSingleton.tick q P w k<date q k P w o ∧
      date q k P w o+1<TrackSingleton.tick q P w (k+1) := by
  have u := chosen q k h
  have p := positive q k
  have a := Tandem.gap q k P w l
  have f : quarter q k*64≤q.P*2^(3*k+96) := by
    rw [quarter,width,Nat.mul_assoc,show 64=2^6 by decide,←Nat.pow_add]
    have t := TrackSingleton.layout k
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (by omega))
  unfold date
  omega

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Solo.Trident
