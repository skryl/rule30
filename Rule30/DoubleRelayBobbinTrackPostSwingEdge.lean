import Rule30.DoubleRelayBobbinTrackPostSwingGate
import Rule30.WatchHeadCanalSoloEdgeResult

/-! Extend the existing Solo Edge receiver, including each of its two regenerated
pins, to cofinal reports on the same Rule 30 row. No extra launch or timer. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Post.Swing
open Quick.Seven.Library
open Quick.Seven.Library.Steer (Present wall run_wall)
open Packet (Has)
set_option Elab.async false
set_option maxHeartbeats 2500000

namespace Edge
open Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Solo
open Armed (Quiet Prefix)
open Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Solo.Edge
  (source gate unmarked launch pinSend pinHold reset switch arrives route edit)
variable {x : Row} {j : Int} {v : Bool} {s : Nat}

theorem off (w : ∀ i<0, x i=wall j i) (h : Quiet x j) (cut : Nat) :
    ¬reports x cut := by
  have eq (t : Nat) (y : Int) (l : y≤0) : run x t y=run (wall j) t y := by
    rw [run_wall]
    exact Armed.Western w h t y l
  rintro ⟨t,_,a⟩
  rw [alarm,eq _ 0 (by omega),eq _ (0-1) (by omega),
    eq _ (0-1) (by omega),eq _ (0-2) (by omega),drift,drift,
    show (0:Int)-1-1=0-2 by omega] at a
  simp at a

theorem after (h : Retry.Ready (run x s) j true) (cut : Nat) :
    reports x cut := by
  rcases h.launch.send with p|p
  · rw [←run_add,←run_add] at p
    exact late p 0 cut
  · rw [←run_add,←run_add] at p
    exact late p 0 cut

theorem inverted (h : Prefix x j 343 (source v)) (l : 137≤j) (cut : Nat) :
    reports x cut ↔ v=false := by
  cases v
  · exact iff_of_true (after (Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Solo.Edge.selected h) cut) rfl
  exact iff_of_false (off (fun i p => h.west i (by omega)) (unmarked h l) cut) (by decide)

theorem straight (h : Prefix x j 153 (gate v)) (l : 137≤j) (cut : Nat) :
    reports x cut ↔ v=true := by
  cases v
  · exact iff_of_false (off (fun i p => h.west i (by omega))
      (Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Solo.Edge.silent h l) cut) (by decide)
  exact iff_of_true (after (launch h) cut) rfl

theorem first (h : Prefix x j 343 (source v)) (l : 137≤j) (b : Bool) (cut : Nat) :
    reports (edit (run x 396) (j+36) b) cut ↔ b=true :=
  straight (Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Solo.Edge.replace (route h).1 b)
    (by omega) cut

theorem second (h : Prefix x j 343 (source v)) (l : 137≤j) (b : Bool) (cut : Nat) :
    reports (reset (run x 440) (j+40) b) cut ↔ b=false := by
  have a := switch (arrives h) b
  cases b
  · exact iff_of_true (after (pinSend a) cut) rfl
  exact iff_of_false (off (fun i p => a.west i (by omega)) (pinHold a (by omega)) cut)
    (by decide)

end Edge

end Rule30.DoubleRelay.Bobbin.Track.Post.Swing
