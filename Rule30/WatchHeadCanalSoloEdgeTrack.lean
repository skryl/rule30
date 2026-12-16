import Rule30.WatchHeadCanalSoloEdgeClock

/-! Mount either physical polarity at one selected Track tap.
The literal program and the real elapsed-time probes remain valid. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Solo.Edge
open Quick.Seven.Library
open Steer (Present)
open Packet (Has)
set_option Elab.async false
set_option maxRecDepth 24000
set_option maxHeartbeats 16000000
open Armed (A B C D F Prefix Live Launch Following Alarm Quiet Check closed beatAt)
open Plan.Packed (join pack pack_bit pack_lt ones)
open Packet (evolve)
open Wait (rawStep roll socket bridge Waiting Miss Returns visit)
open Packet (agree)

namespace Selected
open Fast (Clock)
open TrackBeacon (Word queue)
open Gate (entry port)
open Retry.Selected (T J value physical)
variable (P w : Word) (k n : Nat)
variable (a : Rack)

def device := a.clock (TrackSingleton.mount P w k n) (T P w k) n
  (Retry.Selected.spaceForClock P w k n) _ (Retry.Selected.speed P w k n)

theorem retained : TrackSingleton.equipped (TrackSingleton.base P) P w (device P w k n a) := by
  have h := TrackSingleton.retained P w k n
  have g (c : Clock) (t n : Nat) (r : entry t n≤c.d) (o : Nat) (e : c.P=2^o) :
      (a.clock c t n r o e).E=c.E := rfl
  refine ⟨?_,a.loaded _ _ _ _ _ _ h.2⟩
  rw [device,g,h.1]

theorem every (j : Nat) (e : queue P w j≠[]) :
    let q := TrackSingleton.base P
    let c := device P w k n a
    let x := c.row (TrackSingleton.elapsed q P w j)
    let s := TrackSingleton.wait q j c (Fast.shape (DoubleRelay.Bobbin.Track.Shape.table P))
      (queue P w j).length x
    0<s ∧ TrackSingleton.elapsed q P w j+s=TrackSingleton.elapsed q P w (j+1) :=
  TrackSingleton.prior _ _ _ _ _ (retained P w k n a).1 (retained P w k n a).2 e

theorem assigned :
    let c := device P w k n a
    c.tap (TrackSingleton.rank k)+↑(T P w k)=J P w k n+(21+↑a.d) ∧
    run c.x (T P w k) (J P w k n+(21+↑a.d))=value P w k n := by
  dsimp only [device,J]
  have s := Retry.Selected.location P w k n
  refine ⟨?_,?_⟩
  · rw [a.tap _ _ _ _ _ _ (k:=TrackSingleton.rank k) (by omega),s,entry,Retry.start]
    omega
  change run (a.board (T P w k) n (TrackSingleton.mount P w k n).x) (T P w k)
    (Retry.start (T P w k) n+(21+↑a.d))=value P w k n
  rw [a.rays _ _ _ _ _ (by unfold Retry.start entry;omega),
    show Retry.start (T P w k) n+(21+↑a.d)-↑a.d=port (T P w k) n by unfold Retry.start;omega]
  rfl

theorem borders :
    let q := TrackSingleton.base P
    let t := T P w k
    let x := (device P w k n a).x
    (∀i<Gate.bound t n,x i=Steer.wall 0 i) ∧
      ∀i≥entry t n+(↑(TrackSingleton.raw P).length+2)-q.tap (TrackSingleton.rank k)+↑a.d,
        x i=false := by
  refine ⟨a.lower _ _ _,?_⟩
  intro i hi
  let q := TrackSingleton.base P
  let r : Int := ↑(TrackSingleton.raw P).length+2
  have u : q.tap (TrackSingleton.rank k)≤q.d := by unfold Clock.tap;omega
  have g : q.d≤r := (Flare.Focus.room (TrackSingleton.raw P)).1
  change entry (T P w k) n+r-q.tap (TrackSingleton.rank k)+↑a.d≤i at hi
  change a.board (T P w k) n (TrackSingleton.mount P w k n).x i=false
  rw [a.upper _ _ _ _ (by omega)]
  apply (TrackSingleton.borders P w k n).2
  change entry (T P w k) n+r-q.tap (TrackSingleton.rank k)≤i-↑a.d
  omega

theorem placed : Prefix (run (device P w k n a).x (T P w k)) (J P w k n)
    (21+a.d+1) (a.word (value P w k n)) :=
  a.pad (T P w k) n (TrackSingleton.mount P w k n).x

end Selected
end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Solo.Edge
