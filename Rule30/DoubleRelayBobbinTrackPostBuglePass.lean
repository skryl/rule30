import Rule30.DoubleRelayBobbinTrackPostBugleFrame

/-! Exact high and low report windows, including candidates whose
measurements straddle two turns. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Post.Bugle
open TrackChime
open TrackChime.Courier
open TagRelay TagRelay.Apex
open HiddenTile.Fir (view)
open HiddenTile.Holly.Home.Sixteen (Nibble)
open HiddenTile.Holly.Home.Sixteen renaming Ready → Armed
open Routing.Op (LeftEq)
set_option Elab.async false
set_option maxHeartbeats 450000
set_option maxRecDepth 1800
open Tocsin (pending update wait paused Uses compose plain sizeWait sizeGate)
open Beacon (Blank Frame found)
open Apex (turn)

variable {x y : Row} {a b v : Bool} {i j k l s n t : Nat}

private theorem retime (h : Clip x n b s) (e : b=true → s=t) : Clip x n b t := by
  refine ⟨h.blank,?_⟩
  intro dense z l
  rw [h.exact _ _ l]
  exact and_congr_right fun g => by rw [e g]

private theorem out (g : Armed x (issue i (issue j (issue k (issue l y)))) (Gate.branch v))
    (u : Blank (run x (Apex.period i+(Apex.period j+(Apex.period k+Apex.period l)))))
    (h : i≤15 ∧ j≤15 ∧ k≤15 ∧ l≤15)
    (f : Gate.branch v≠5 ∧ turn i (Gate.branch v)≠5 ∧ turn j (turn i (Gate.branch v))≠5 ∧
      (turn k (turn j (turn i (Gate.branch v)))=5 ↔ b=true)) :
    Clip x (Apex.period i+(Apex.period j+(Apex.period k+Apex.period l))) b
      (Apex.period i+(Apex.period j+(Apex.period k+2109))) := by
  rw [run_add,run_add,run_add] at u
  apply earlier (ordinary g h.1) _ f.1
  apply earlier (ordinary (returned g) h.2.1) _ f.2.1
  apply earlier (ordinary (returned (returned g)) h.2.2.1) _ f.2.2.1
  exact clip (ordinary (returned (returned (returned g))) h.2.2.2) u f.2.2.2

theorem lead (g : Armed x (beginTurn a y) (Gate.branch v))
    (u : Blank (run x 67628)) :
    Clip x 67628 (a && v) 52701 := by
  cases a
  · apply retime (out (i:=5) (j:=0) (k:=4) (l:=1) (b:=false && v) (y:=y) g u
      (by decide) (by cases v <;> decide +kernel))
    simp
  exact out (i:=5) (j:=1) (k:=0) (l:=4) (y:=y) g u (by decide)
    (by cases v <;> decide +kernel)

private theorem home (g : Armed x (issue i (issue j (issue k (back l y)))) (pending v))
    (u : Blank (run x (Apex.period i+(Apex.period j+(Apex.period k+(Apex.period l+2082))))))
    (h : i≤15 ∧ j≤15 ∧ k≤15 ∧ l≤15)
    (f : pending v≠5 ∧ (turn i (pending v)=5 ↔ b=true) ∧ turn j (turn i (pending v))≠5 ∧
      turn k (turn j (turn i (pending v)))≠5) :
    Clip x (Apex.period i+(Apex.period j+(Apex.period k+(Apex.period l+2082)))) b
      (Apex.period i+2109) := by
  rw [run_add,run_add,run_add] at u
  have z := clip (b:=false) (homeward (returned (returned (returned g))) h.2.2.2) u
    (by simp [f.2.2.2])
  have q := earlier (ordinary (returned (returned g)) h.2.2.1) z f.2.2.1
  exact earlier (ordinary g h.1) (now (ordinary (returned g) h.2.1) q f.2.1) f.1

theorem closing (g : Armed x (endTurn a b y) (pending v))
    (u : Blank (run x 71000)) :
    Clip x 71000 (a && !v) 19317 := by
  cases a <;> cases b
  · apply retime (home (i:=0) (j:=11) (k:=5) (l:=9) (b:=false && !v) (y:=y) g u
      (by decide) (by cases v <;> decide +kernel))
    simp
  · apply retime (home (i:=1) (j:=7) (k:=4) (l:=13) (b:=false && !v) (y:=y) g u
      (by decide) (by cases v <;> decide +kernel))
    simp
  · exact home (i:=6) (j:=1) (k:=3) (l:=15) (y:=y) g u
      (by decide) (by cases v <;> decide +kernel)
  · exact home (i:=6) (j:=2) (k:=3) (l:=14) (y:=y) g u
      (by decide) (by cases v <;> decide +kernel)

end Rule30.DoubleRelay.Bobbin.Track.Post.Bugle
