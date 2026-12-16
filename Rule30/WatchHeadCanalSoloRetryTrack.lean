import Rule30.WatchHeadCanalSoloRetryClock

import Rule30.TrackSingletonResult

/-! One selected Track visit. The two earlier B opportunities on
this orbit are deliberately empty. The true moving sample decides
whether a third high is admitted 44 ticks after the selected visit. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Solo.Retry
open Quick.Seven.Library
open Steer (Present)
open Packet (Has)
set_option Elab.async false
set_option maxRecDepth 24000
set_option maxHeartbeats 100000
open Armed (A B C D F Prefix Live Launch Following Alarm Quiet Check closed beatAt)

namespace Selected
open Fast (Clock)
open TrackBeacon (Word queue)
open Gate (entry port)

variable (P w : Word) (k n : Nat)

def T := TrackSingleton.tick (TrackSingleton.base P) P w k
def J := start (T P w k) n
def value := run (TrackSingleton.mount P w k n).x (T P w k) (port (T P w k) n)

theorem location : (TrackSingleton.mount P w k n).tap (TrackSingleton.rank k)=entry (T P w k) n := by
  have z := TrackSingleton.placedRank P w k n
  unfold T entry
  omega

theorem spaceForClock : entry (T P w k) n≤(TrackSingleton.mount P w k n).d := by
  rw [←location];unfold Clock.tap;omega

theorem speed : (TrackSingleton.mount P w k n).P=2^Flare.Focus.orderOf (TrackSingleton.raw P) := by
  have q (c : Clock) (j t n r : Nat) (h : c.P=2^r) :
      (Landing.clock c j t n r h).P=c.P := rfl
  rw [TrackSingleton.mount,q,TrackSingleton.senderPeriod,TrackSingleton.power]

def device := clock (TrackSingleton.mount P w k n) (T P w k) n (spaceForClock P w k n) _ (speed P w k n)

theorem retained : TrackSingleton.equipped (TrackSingleton.base P) P w (device P w k n) := by
  have h := TrackSingleton.retained P w k n
  have g (c : Clock) (t n : Nat) (r : entry t n≤c.d) (o : Nat) (e : c.P=2^o) :
      (clock c t n r o e).E=c.E := rfl
  refine ⟨?_,loaded _ _ _ _ _ _ h.2⟩
  rw [device,g,h.1]

theorem every (j : Nat) (e : queue P w j≠[]) :
    let q := TrackSingleton.base P
    let c := device P w k n
    let x := c.row (TrackSingleton.elapsed q P w j)
    let s := TrackSingleton.wait q j c (Fast.shape (DoubleRelay.Bobbin.Track.Shape.table P))
      (queue P w j).length x
    0<s ∧ TrackSingleton.elapsed q P w j+s=TrackSingleton.elapsed q P w (j+1) :=
  TrackSingleton.prior _ _ _ _ _ (retained P w k n).1 (retained P w k n).2 e

theorem assigned :
    let c := device P w k n
    c.tap (TrackSingleton.rank k)+↑(T P w k)=J P w k n+58 ∧
    run c.x (T P w k) (J P w k n+58)=value P w k n := by
  dsimp only [device,J]
  have a := location P w k n
  refine ⟨?_,?_⟩
  · rw [tap _ _ _ _ _ _ (k:=TrackSingleton.rank k) (by omega),a,entry,start]
    omega
  change run (board (T P w k) n (TrackSingleton.mount P w k n).x) (T P w k) (start (T P w k) n+58)=value P w k n
  rw [rays _ _ _ _ _ (by unfold start entry;omega),
    show start (T P w k) n+58-37=port (T P w k) n by unfold start;omega]
  rfl

theorem physical :
    value P w k n=false ↔ TrackSingleton.contact (TrackSingleton.base P) k (queue P w k)=false := by
  rw [←TrackSingleton.mountSite,TrackSingleton.mount]
  let q := TrackSingleton.sender (TrackSingleton.base P) w
  let r := TrackSingleton.rank k
  let t := T P w k
  let x := Landing.source q r t n
  change run (Gate.stage t n x) t (port t n)=false ↔ Welcome.seen (Gate.stage t n x)
  rw [Gate.rays _ _ _ _ _ (by unfold entry;omega)]
  exact (Welcome.selected x t n).2.2.1.symm

theorem admittedHere :
    Alarm (device P w k n).x ↔ TrackSingleton.contact (TrackSingleton.base P) k (queue P w k)=false :=
  (admitted (T P w k) n (TrackSingleton.mount P w k n).x).trans (physical P w k n)

end Selected
end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Solo.Retry
