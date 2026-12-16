import Rule30.WatchHeadCanalSoloEdgePin

/-! The two racks supply opposite polarities at the same chosen
Track command. The long rack regenerates a complemented contact for
the short rack on its own orbit, without an edit or external read. -/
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

theorem front : Prefix (run (device P w k n outer).x (T P w k)) (J P w k n)
    343 (source (value P w k n)) := placed P w k n outer

theorem rear : Prefix (run (device P w k n inner).x (T P w k)) (J P w k n)
    153 (gate (value P w k n)) := placed P w k n inner

theorem low : Alarm (device P w k n outer).x ↔
    TrackSingleton.contact (TrackSingleton.base P) k (queue P w k)=false := by
  rw [←Retry.Selected.physical P w k n]
  have l : 137≤J P w k n := (Retry.space (T P w k) n).2.1
  have a := front P w k n
  constructor
  · intro u
    cases h : value P w k n
    · rfl
    rw [h] at a
    exact False.elim (Armed.quiet
      (outer.whole (T P w k) n (TrackSingleton.mount P w k n).x (unmarked a l)) u)
  exact fun h => Retry.later ((station a l).2 h)

theorem high : Alarm (device P w k n inner).x ↔
    TrackSingleton.contact (TrackSingleton.base P) k (queue P w k)=true := by
  rw [←Bool.not_eq_false,←Retry.Selected.physical P w k n,Bool.not_eq_false]
  have l : 137≤J P w k n := (Retry.space (T P w k) n).2.1
  have a := rear P w k n
  constructor
  · intro u
    cases h : value P w k n
    · rw [h] at a
      exact False.elim (Armed.quiet
        (inner.whole (T P w k) n (TrackSingleton.mount P w k n).x (silent a l)) u)
    rfl
  exact fun h => Retry.later ((actual a l).2 h)

theorem handoff :
    let x := (device P w k n outer).x
    let t := T P w k
    let j := J P w k n
    let c := value P w k n
    Rounds (run x t) j 18 ∧
    Prefix (run x (t+396)) (j+36) 153 (gate (!c)) ∧
    run x (t+396) (j+188)=(!c) ∧
    Returns (run x (t+396)) (j+36) 2 ∧
    (c=false → Retry.Ready (run x (t+627)) (j+57) true) ∧
    (c=true → Present (run x (t+605)) (j+55) true) ∧
    (Alarm x ↔ run x (t+396) (j+188)=true) := by
  dsimp only
  have f := front P w k n
  have a := (route f).1
  rw [run_add,run_add,run_add]
  refine ⟨waiting f,a,(generated f).2,more a,?_,?_,?_⟩
  · intro e;rw [e] at f;exact selected f
  · intro e
    rw [e] at a
    have g := lock a
    rw [←run_add,show J P w k n+36+19=J P w k n+55 by omega] at g
    exact g
  rw [low,←Retry.Selected.physical P w k n,(generated f).2];simp

theorem second :
    let x := (device P w k n outer).x
    let t := T P w k
    let j := J P w k n
    run x (t+440) (j+164)=value P w k n ∧
    (Alarm x ↔ run x (t+440) (j+164)=false) ∧
    (∀p,Alarm (reset (run x (t+440)) (j+40) p) ↔ p=false) := by
  dsimp only
  rw [run_add]
  have f := front P w k n
  refine ⟨copied f,?_,decision f (Retry.space (T P w k) n).2.1⟩
  rw [low,←Retry.Selected.physical P w k n,copied f]

open DoubleRelay.Bobbin
open DoubleRelay.Bobbin.Track

theorem terminal {P w : Word} {H : Nat} (a : Approaches P w)
    (hP : 0<P.length) (e : DoubleRelay.Bobbin.Track.Ends (DoubleRelay.Bobbin.Track.boundary P w) H) (n : Nat)
    (d : Nat) (hd : d=30 ∨ d=20 ∨ d=10) :
    let k := H-d
    let x := (device P w k n outer).x
    run x (T P w k+396) (J P w k n+188)=true ∧
    Retry.Ready (run x (T P w k+627)) (J P w k n+57) true ∧ Alarm x := by
  have g := ((TrackSingleton.train (TrackSingleton.base P) a hP e).2 d hd).1
  have v := (Retry.Selected.physical P w (H-d) n).2 g
  have r := (handoff P w (H-d) n).2.2
  exact ⟨r.1.trans (by rw [v];rfl),r.2.2.1 v,(low P w _ n).2 g⟩

theorem family {m : Nat} (p : Weave.Counter.Program (Fin m)) (s : Two.Config (Fin m)) (n : Nat) :
    (∃k,Alarm (device Twin.Fixed.P (TrackSingleton.input p s) k n outer).x) ↔
      Halts (Two.step p) (Two.stopped p) s := by
  rw [←TrackSingleton.family p s n]
  exact exists_congr (fun k => (low _ _ k n).trans (TrackSingleton.mountSite _ _ k n).symm)

end Selected
end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Solo.Edge
