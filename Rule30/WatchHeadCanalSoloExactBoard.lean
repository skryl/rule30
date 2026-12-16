import Rule30.WatchHeadCanalSoloExactTruth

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

open DoubleRelay.Bobbin
open DoubleRelay.Bobbin.Track

namespace Selected

variable (P w : Word) (k n : Nat)


abbrev live := Trident.Selected.live P w
abbrev order := Trident.Selected.order P
theorem power : (live P w).P=2^order P := Trident.Selected.power P w

def atTime := date (TrackSingleton.base P) k (order P) P w
def mode := sign (TrackSingleton.base P) k (order P)
def socket := Trident.rack (mode P k) 1
def device := Trident.Adapter.board (live P w) (TrackSingleton.rank k) (atTime P w k) n (power P w)
  (socket P k)

theorem retained :
    TrackSingleton.equipped (TrackSingleton.base P) P w (device P w k n) := by
  have a := TrackSingleton.literal P w
  exact ⟨a.1,Trident.Adapter.header (live P w) _ _ _ (power P w) (socket P k) a.2⟩

theorem every (j : Nat) (e : TrackBeacon.queue P w j≠[]) :
    let q := device P w k n
    let c := TrackSingleton.base P
    let x := q.row (TrackSingleton.elapsed c P w j)
    let s := TrackSingleton.wait c j q (Fast.shape (Shape.table P))
      (TrackBeacon.queue P w j).length x
    0<s ∧ TrackSingleton.elapsed c P w j+s=TrackSingleton.elapsed c P w (j+1) :=
  TrackSingleton.prior _ _ _ _ _ (retained P w k n).1 (retained P w k n).2 e

theorem borders :
    let x := (device P w k n).x
    (∀i<Gate.bound (atTime P w k) n,x i=Steer.wall 0 i) ∧ ∃a,∀i≥a,x i=false :=
  Trident.Adapter.limits (live P w) (TrackSingleton.rank k) (atTime P w k) n (power P w) (socket P k)
    (↑(TrackSingleton.raw P).length+2) (TrackSingleton.outside P w).2

theorem preserves (s : Nat) :
    Triple.ray (device P w k n) (TrackSingleton.rank k) s=
    Triple.ray (live P w) (TrackSingleton.rank k) s :=
  Trident.Adapter.preserves (live P w) (TrackSingleton.rank k) (atTime P w k) n (power P w) (socket P k) s


def raw (c : Clock) (t : Nat) :=
  (Trident.mask (mode P k) 1).testBit (Triple.timed c (TrackSingleton.rank k) t)=true

theorem mounted : Alarm (device P w k n).x ↔ raw P k (live P w) (atTime P w k) :=
  Trident.Adapter.signal (live P w) (TrackSingleton.rank k) (atTime P w k) n (power P w) (mode P k) 1

theorem physical : Alarm (device P w k n).x ↔ raw P k (device P w k n) (atTime P w k) := by
  have e (t : Nat) : Triple.timed (device P w k n) (TrackSingleton.rank k) t=
      Triple.timed (live P w) (TrackSingleton.rank k) t := by
    unfold Triple.timed
    rw [preserves,preserves]
  rw [mounted,raw,raw,e]

theorem contact (a : Approaches P w) (hP : 0<P.length) :
    raw P k (live P w) (atTime P w k) ↔ singleton P w k :=
  observed (k:=k) a hP (TrackSingleton.base P) (TrackSingleton.power P)

theorem alarm (a : Approaches P w) (hP : 0<P.length) :
    Alarm (device P w k n).x ↔ singleton P w k :=
  (mounted P w k n).trans (contact P w k a hP)

end Selected
end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Solo.Exact
