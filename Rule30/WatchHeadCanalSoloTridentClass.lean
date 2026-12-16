import Rule30.WatchHeadCanalSoloTridentCalibration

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

variable (k : Nat) (u : Word)
def Normal := u.length=0 ∨ TrackSingleton.goal k≤u.length
def mark := decide (0<TrackSingleton.goal k ∧ u.length=TrackSingleton.goal k)
def sum := (TrackBeacon.tip u).toNat+(mark k u).toNat

theorem small : sum k u≤2 := by
  unfold sum
  cases TrackBeacon.tip u <;> cases mark k u <;> decide

theorem terminal :
    sum k u=2 ↔ 0<TrackSingleton.goal k ∧ u.length=TrackSingleton.goal k ∧ TrackBeacon.tip u=true := by
  rw [show (0<TrackSingleton.goal k ∧ u.length=TrackSingleton.goal k ∧ TrackBeacon.tip u=true) ↔
      mark k u=true ∧ TrackBeacon.tip u=true by simp [mark,and_assoc]]
  unfold sum
  cases TrackBeacon.tip u <;> cases mark k u <;> decide

theorem marker (s : Normal k u) :
    TrackSingleton.pointer k u.length=TrackSingleton.unit k*(mark k u).toNat := by
  rcases s with v|v
  · have z : mark k u=false := decide_eq_false (by omega)
    simp [TrackSingleton.pointer,z,v]
  rcases Nat.eq_or_lt_of_le v with b|b
  · by_cases a : 0<TrackSingleton.goal k
    · rw [b] at a
      rw [←b,TrackSingleton.atEnd _ (by omega)]
      simp [mark,←b,show 0<TrackSingleton.goal k by omega]
    simp [TrackSingleton.pointer,mark,←b,show TrackSingleton.goal k=0 by omega]
  simp [TrackSingleton.beyond b,mark,Nat.ne_of_gt b]

variable (q : Clock)

theorem low (s : Normal k u) :
    2^(3*k)*TrackSingleton.low q k u.length (TrackBeacon.tip u)=
      Tandem.reference q k+width k*sum k u := by
  rw [TrackSingleton.low,marker k u s,Tandem.reference,width,Nat.pow_add,sum]
  unfold TrackSingleton.unit
  simp only [Nat.mul_add,Nat.mul_assoc,Nat.add_assoc]

theorem equals (s : Normal k u) :
    sum k u=2 ↔ TrackSingleton.contact q k u=false := by
  rw [terminal]
  rcases s with v|v
  · rw [List.length_eq_zero_iff.mp v,TrackSingleton.blank];simp;omega
  by_cases a : 0<TrackSingleton.goal k
  · rw [TrackSingleton.response _ _ _ a v];simp [a]
  rw [TrackSingleton.unarmed _ _ _ (by omega)];simp [a]

theorem sameBand (s : Normal k u) (t : Nat) (i : Int) (l : q.tap (TrackSingleton.rank k)≤i) :
    Ruler.frame (q.row (TrackSingleton.age q k u)) t i=
      Ruler.frame (q.row (Tandem.reference q k+width k*sum k u)) t i := by
  refine Ruler.same (a:=q.tap (TrackSingleton.rank k)) ?_ t _ l
  intro a lo
  rw [TrackSingleton.age,Nat.mul_add,low _ _ q s,TrackSingleton.scale,
    ←Nat.mul_assoc (2^(3*k)) (2^96),←Nat.pow_add]
  have g := (TrackSingleton.layout k).2.1
  exact q.periodic _ _ _ a (Int.lt_of_lt_of_le
    (q.decreasing (by unfold TrackSingleton.rank;omega)) lo)

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Solo.Trident
