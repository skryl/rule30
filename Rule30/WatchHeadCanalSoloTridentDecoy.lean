import Rule30.WatchHeadCanalSoloTridentCopies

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

def fake (o i : Nat) :=
  date q k P w o+quarter q k*(2-sum k (TrackBeacon.queue P w k))+4*quarter q k*i

theorem matchBand (o m i t : Nat) (a : m≤2) (j : Int) (l : 0≤j) :
    model q k o m (quarter q k*(2-m)+4*quarter q k*i+t) j=model q k o 2 t j := by
  have e := Nat.mul_add (quarter q k) m (2-m)
  rw [Nat.add_sub_of_le a] at e
  rw [model,model,show spot q k o+quarter q k*m+(quarter q k*(2-m)+4*quarter q k*i+t)=
    spot q k o+quarter q k*2+t+4*quarter q k*i by omega,repeatBand _ _ _ _ _ (by omega)]

theorem inside {o i : Nat} (h : q.P=2^o) (l : TrackBeacon.queue P w k≠[])
    (a : sum k (TrackBeacon.queue P w k)<2) (u : i<14) :
    date q k P w o<fake q k P w o i ∧ fake q k P w o i+1<TrackSingleton.tick q P w (k+1) := by
  have y := chosen q k h
  have p := positive q k
  have b := Tandem.gap q k P w l
  have f : quarter q k*64≤q.P*2^(3*k+96) := by
    rw [quarter,width,Nat.mul_assoc,show 64=2^6 by decide,←Nat.pow_add]
    have t := TrackSingleton.layout k
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (by omega))
  have e := Nat.mul_le_mul_left (quarter q k)
    (show 2-sum k (TrackBeacon.queue P w k)≤2 by omega)
  have z := Nat.mul_pos p (show 0<2-sum k (TrackBeacon.queue P w k) by omega)
  have d := Nat.mul_le_mul_left (4*quarter q k) (show i≤13 by omega)
  unfold fake date;omega

open DoubleRelay.Bobbin
open DoubleRelay.Bobbin.Track
namespace Selected
def decoy (i : Nat) := fake (TrackSingleton.base P) k P w (order P) i

theorem aliases (n : Nat) (s : Normal k (TrackBeacon.queue P w k)) (l : TrackBeacon.queue P w k≠[])
    (a : sum k (TrackBeacon.queue P w k)<2) :
    let c := device P w k n 4
    let r := TrackSingleton.rank k
    ¬Alarm c.x ∧
    (∀i,i<14 → atTime P w k<decoy k P w i ∧
      decoy k P w i+1<TrackSingleton.tick (TrackSingleton.base P) P w (k+1)) ∧
    ∀i t j,0≤j → Ruler.frame c.x (decoy k P w i+t) (c.tap r+j)=
      model (TrackSingleton.base P) k (order P) 2 t j := by
  dsimp only
  refine ⟨?_,fun _ u => inside _ _ _ _ (TrackSingleton.power P) l a u,?_⟩
  · intro y
    have := (equals _ _ _ s).mpr ((selected n s).mp y)
    omega
  intro i t j b
  have g := loadedModel n P w k 4 s
    (quarter (TrackSingleton.base P) k*(2-sum k (TrackBeacon.queue P w k))+
      4*quarter (TrackSingleton.base P) k*i+t) j b
  rw [matchBand _ _ _ _ _ _ (small _ _) _ b] at g
  unfold decoy fake
  rw [Nat.add_assoc (date _ _ _ _ _),Nat.add_assoc (date _ _ _ _ _)]
  exact g

end Selected
end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Solo.Trident
