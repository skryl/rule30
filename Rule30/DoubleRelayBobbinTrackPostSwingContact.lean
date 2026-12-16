import Rule30.DoubleRelayBobbinTrackPostSwingEdge

/-! Both selected Track receivers can be inspected at any restart time.
The chosen command and its receiver remain part of the initial installation. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Post.Swing
open Quick.Seven.Library
open Quick.Seven.Library.Steer (Present wall run_wall)
open Packet (Has)
set_option Elab.async false
set_option maxHeartbeats 2500000

namespace Contact
open Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Solo
open Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Solo.Edge (outer inner Rack)
open Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Solo.Edge.Selected
  (device front rear)
open Retry.Selected (T J value)
open TrackBeacon (Word queue)

variable (P w : Word) (k n : Nat)

private theorem extend (a : Rack) (x : Row) (t n : Nat)
    (h : Armed.Quiet (run (a.board t n x) t) (Retry.start t n)) (cut : Nat) :
    ¬reports (a.board t n x) cut := by
  have g := (Retry.space t n).1
  exact Edge.off (fun i l => a.lower t n x i (by omega)) (a.whole t n x h) cut

theorem rewind {x : Row} {t cut : Nat} (h : reports (run x t) cut) : reports x cut := by
  obtain ⟨u,l,a⟩ := h
  exact ⟨t+u,by omega,(shift _ _ _ _).mp a⟩

theorem low (cut : Nat) : reports (device P w k n outer).x cut ↔
    TrackSingleton.contact (TrackSingleton.base P) k (queue P w k)=false := by
  rw [←Retry.Selected.physical P w k n]
  have l : 137≤J P w k n := (Retry.space (T P w k) n).2.1
  have a := front P w k n
  constructor
  · intro h
    cases e : value P w k n
    · rfl
    rw [e] at a
    exact False.elim (extend outer (TrackSingleton.mount P w k n).x (T P w k) n
      (Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Solo.Edge.unmarked a l) cut h)
  exact fun e => rewind ((Edge.inverted a l cut).mpr e)

theorem high (cut : Nat) : reports (device P w k n inner).x cut ↔
    TrackSingleton.contact (TrackSingleton.base P) k (queue P w k)=true := by
  rw [←Bool.not_eq_false,←Retry.Selected.physical P w k n,Bool.not_eq_false]
  have l : 137≤J P w k n := (Retry.space (T P w k) n).2.1
  have a := rear P w k n
  constructor
  · intro h
    cases e : value P w k n
    · rw [e] at a
      exact False.elim (extend inner (TrackSingleton.mount P w k n).x (T P w k) n
        (Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Solo.Edge.silent a l) cut h)
    rfl
  exact fun e => rewind ((Edge.straight a l cut).mpr e)

theorem causal (b : Bool) (cut : Nat) :
    let x := (device P w k n outer).x
    let t := T P w k
    let j := J P w k n
    (reports (Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Solo.Edge.edit
        (run x (t+396)) (j+36) b) cut ↔ b=true) ∧
    (reports (Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Solo.Edge.reset
        (run x (t+440)) (j+40) b) cut ↔ b=false) := by
  dsimp only
  rw [run_add,run_add]
  have l : 137≤J P w k n := (Retry.space (T P w k) n).2.1
  exact ⟨Edge.first (front P w k n) l b cut,Edge.second (front P w k n) l b cut⟩

open DoubleRelay.Bobbin.Track
theorem family {m : Nat} (p : Weave.Counter.Program (Fin m)) (s : Two.Config (Fin m)) (n : Nat) :
    (∃ k, ∀ cut, reports (device Twin.Fixed.P (TrackSingleton.input p s) k n outer).x cut)
      ↔ Halts (Two.step p) (Two.stopped p) s := by
  rw [←TrackSingleton.family p s n]
  apply exists_congr
  intro k
  constructor
  · intro h
    exact (TrackSingleton.mountSite _ _ k n).mpr ((low _ _ k n 0).mp (h 0))
  · intro h cut
    exact (low _ _ k n cut).mpr ((TrackSingleton.mountSite _ _ k n).mp h)

end Contact

end Rule30.DoubleRelay.Bobbin.Track.Post.Swing
