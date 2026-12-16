import Rule30.WatchHeadCanalSoloRetryTrack
import Rule30.WatchHeadCanalSoloRetryExact

/-! Every selected installation has the first two quiet observations.
One form of the physical condition is forced for each of the three
true terminal commands on its respective installation. -/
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

open DoubleRelay.Bobbin.Track (Approaches Ends)

theorem borders :
    let q := TrackSingleton.base P
    let t := T P w k
    let x := (device P w k n).x
    (∀i<Gate.bound t n,x i=Steer.wall 0 i) ∧
      ∀i≥entry t n+(↑(TrackSingleton.raw P).length+2)-q.tap (TrackSingleton.rank k)+37,
        x i=false := by
  refine ⟨lower _ _ _,?_⟩
  intro i hi
  let q := TrackSingleton.base P
  let r : Int := ↑(TrackSingleton.raw P).length+2
  have u : q.tap (TrackSingleton.rank k)≤q.d := by unfold Clock.tap;omega
  have g : q.d≤r := (Flare.Focus.room (TrackSingleton.raw P)).1
  change entry (T P w k) n+r-q.tap (TrackSingleton.rank k)+37≤i at hi
  change board (T P w k) n (TrackSingleton.mount P w k n).x i=false
  rw [upper _ _ _ _ (by omega)]
  apply (TrackSingleton.borders P w k n).2
  change entry (T P w k) n+r-q.tap (TrackSingleton.rank k)≤i-37
  omega

theorem loadedPad :
    Prefix (run (device P w k n).x (T P w k)) (J P w k n) 59
      (program true false false (value P w k n)) :=
  pad (T P w k) n (TrackSingleton.mount P w k n).x

theorem listen :
    let x := (device P w k n).x
    let t := T P w k
    let j := J P w k n
    Ready (run x t) j false ∧ Ready (run x (t+22)) (j+2) false ∧
    run x (t+33) (j+41)=value P w k n ∧
    (value P w k n=false → Ready (run x (t+44)) (j+4) true) ∧
    (value P w k n=true → Present (run x (t+44)) (j+4) true) := by
  dsimp only
  rw [run_add,run_add,run_add]
  have h := loadedPad P w k n
  refine ⟨(ports h).1,second h,?_,?_,(third h).2⟩
  · rw [generated h];cases value P w k n <;> rfl
  exact fun e => (third h).1 (by simp [e])

theorem terminalAlarm {P w : Word} {H : Nat} (a : Approaches P w)
    (hP : 0<P.length) (e : DoubleRelay.Bobbin.Track.Ends (DoubleRelay.Bobbin.Track.boundary P w) H) (n : Nat)
    (d : Nat) (hd : d=30 ∨ d=20 ∨ d=10) :
    let k := H-d
    let x := (device P w k n).x
    Ready (run x (T P w k+44)) (J P w k n+4) true ∧ Alarm x := by
  have g := ((TrackSingleton.train (TrackSingleton.base P) a hP e).2 d hd).1
  exact ⟨(listen P w _ n).2.2.2.1 ((physical P w _ n).2 g),(admittedHere P w _ n).2 g⟩

open DoubleRelay.Bobbin
open DoubleRelay.Bobbin.Track

theorem family {m : Nat} (p : Weave.Counter.Program (Fin m)) (s : Two.Config (Fin m)) (n : Nat) :
    (∃k,Alarm (device Twin.Fixed.P (TrackSingleton.input p s) k n).x) ↔
      Halts (Two.step p) (Two.stopped p) s := by
  rw [←TrackSingleton.family p s n]
  exact exists_congr (fun k => (admittedHere _ _ k n).trans
    (TrackSingleton.mountSite _ _ k n).symm)

end Selected
end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Solo.Retry
