import Rule30.WatchHeadCanalSoloTridentRack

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

open DoubleRelay.Bobbin
open DoubleRelay.Bobbin.Track

namespace Selected

variable (P w : Word) (k n : Nat) (v : Fin 8)

def live := TrackSingleton.sender (TrackSingleton.base P) w
def order := Queue.Flare.Focus.orderOf (TrackSingleton.raw P)
def atTime := date (TrackSingleton.base P) k P w (order P)
def sign := polarity (TrackSingleton.base P) k (order P)
def socket := rack (sign P k) v
theorem power : (live P w).P=2^order P := TrackSingleton.power P
def device := Adapter.board (live P w) (TrackSingleton.rank k) (atTime P w k) n (power P w)
  (socket P k v)

theorem retained :
    TrackSingleton.equipped (TrackSingleton.base P) P w (device P w k n v) := by
  have a := TrackSingleton.literal P w
  exact ⟨a.1,Adapter.header (live P w) _ _ _ (power P w) (socket P k v) a.2⟩

theorem every (j : Nat) (e : TrackBeacon.queue P w j≠[]) :
    let q := device P w k n v
    let c := TrackSingleton.base P
    let x := q.row (TrackSingleton.elapsed c P w j)
    let s := TrackSingleton.wait c j q (Fast.shape (Shape.table P))
      (TrackBeacon.queue P w j).length x
    0<s ∧ TrackSingleton.elapsed c P w j+s=TrackSingleton.elapsed c P w (j+1) :=
  TrackSingleton.prior _ _ _ _ _ (retained P w k n v).1 (retained P w k n v).2 e

theorem borders :
    let x := (device P w k n v).x
    (∀i<Gate.bound (atTime P w k) n,x i=Steer.wall 0 i) ∧ ∃a,∀i≥a,x i=false :=
  Adapter.limits (live P w) (TrackSingleton.rank k) (atTime P w k) n (power P w) (socket P k v)
    (↑(TrackSingleton.raw P).length+2) (TrackSingleton.outside P w).2

theorem preserves (s : Nat) :
    Triple.ray (device P w k n v) (TrackSingleton.rank k) s=
    Triple.ray (live P w) (TrackSingleton.rank k) s :=
  Adapter.preserves _ _ _ _ _ _ _

theorem measured (s : Normal k (TrackBeacon.queue P w k)) :
    let c := device P w k n v
    let i := TrackSingleton.rank k
    let t := atTime P w k
    let m := sum k (TrackBeacon.queue P w k)
    Triple.ray c i t=leading m ∧ Triple.ray c i (t+1)=trailing (sign P k) m := by
  dsimp only
  rw [preserves,preserves]
  exact sample _ _ _ _ (TrackSingleton.power P) s

theorem alarm (s : Normal k (TrackBeacon.queue P w k)) :
    Alarm (device P w k n v).x ↔ v.val.testBit (sum k (TrackBeacon.queue P w k))=true := by
  have a := Adapter.signal (live P w) (TrackSingleton.rank k) (atTime P w k) n (power P w)
    (sign P k) v
  have h : Triple.timed (live P w) (TrackSingleton.rank k) (atTime P w k)=
      selector (sign P k) (sum k (TrackBeacon.queue P w k)) := timed _ _ _ _ (TrackSingleton.power P) s
  rw [h,table _ _ _ (small _ _)] at a
  exact a

end Selected
end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Solo.Trident
