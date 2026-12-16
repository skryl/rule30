import Rule30.WatchHeadCanalSoloTandemSearch

/-! The choice of offset uses only rank, program clock and desired
neighbor. It never consults the queue, an input letter or an outcome. -/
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

def seek (L d : Nat) (c : Bool) :=
  let m := next q k L d c
  if Triple.ray q k m then m else m+q.P*2^k

theorem found (L d : Nat) (c : Bool) (e : q.P*2^k=2^d) (p : 0<d) :
    L≤seek q k L d c ∧ seek q k L d c≤L+2*(q.P*2^k) ∧ both q k (seek q k L d c) true c := by
  obtain ⟨a,b,u⟩ := recover q k L d c e p
  dsimp only [seek]
  split
  · exact ⟨a,by omega,by assumption,u⟩
  next h =>
    exact ⟨by omega,by omega,by rw [Triple.flip,Bool.eq_false_iff.mpr h];rfl,
      by rw [repeatEast,u]⟩

def half := q.P*2^(TrackSingleton.rank k)
def reference := 2^(3*k)*(TrackSingleton.start+TrackSingleton.unit k*TrackSingleton.adjust q k)
def anchor := q.P*reference q k
def first (c : Bool) := anchor q k+1+(if c then 3*half q k else 0)
def delay (c : Bool) := seek q (TrackSingleton.rank k) (first q k c) (96+TrackSingleton.rank k) c
    -anchor q k

theorem positive : 0<half q k := Nat.mul_pos q.positive (Nat.two_pow_pos _)

theorem chosen (e : q.P=2^96) (c : Bool) :
    let r := if c then 3*half q k else 0
    r<delay q k c ∧ delay q k c≤r+1+2*half q k ∧
      both q (TrackSingleton.rank k) (anchor q k+delay q k c) true c := by
  have f : q.P*2^(TrackSingleton.rank k)=2^(96+TrackSingleton.rank k) :=
    by rw [e,←Nat.pow_add]
  obtain ⟨a,b,u⟩ := found q _ (first q k c) _ c f (by omega)
  rw [delay,Nat.add_sub_of_le (show anchor q k ≤ seek q (TrackSingleton.rank k)
      (first q k c) (96+TrackSingleton.rank k) c from
      Nat.le_trans (by unfold first;omega) a)]
  change _≤first q k c+2*half q k at b
  unfold first at *
  exact ⟨by omega,by omega,u⟩

theorem ordering (e : q.P=2^96) :
    0<delay q k false ∧ delay q k false<delay q k true ∧ delay q k true≤6*half q k := by
  have a := chosen q k e false
  have b := chosen q k e true
  have c := positive q k
  simp only [Bool.false_eq_true,if_false,if_true] at a b
  omega

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Solo.Tandem
