import Rule30.LampStopOctaveAlarm
import Rule30.GridRevisitPhaseWheelEditAlarm
import Rule30.TrackSpoolQuotientTapRun

/-!
The age-63 diagnostic changes the later alarm on the original
schedule. The opposite state physically traverses the same unread
suffix. The edited orbit is a causal test, not an execution step.
-/
namespace Rule30.LampStop.Octave
open Grid.Revisit.PhaseCounter
open TrackSpool.Quotient
open HiddenTile.Register (detector)

variable {x : Row} {D t k : Nat} {i : Fin 8} {v : List Op} {u : Bool}

theorem resume (q : 3552*v.length+7003+t+k=D)
    (h : Edge (run x t) (origin D v.length) .a i)
    (w : ∀r,r<origin D v.length → run x t r=west D v r) (s : Nat) :
    detector.fires (run x s) ↔ s+k=Dock.date D ∧ execute v i=1 := by
  obtain ⟨a,b⟩ := finish h w
  rw [←run_add] at a b
  have r := Wheel.Edit.resume (x:=x) (v:=[]) (D:=D) (k:=k) (t:=t+(3552*v.length+897))
    (i:=report (execute v i)) (by rw [List.length_nil];omega) a b s
  rw [r,Wheel.execute]
  exact and_congr_right fun _ => (by decide : ∀i,report i=1 ↔ i=1) _

theorem exchangeAlarm (q : 3552*(v.length+1)+7003+t=D)
    (h : Edge x (origin D (v.length+1)) .a (Tap.start u))
    (w : ∀r,r<origin D (v.length+1) → x r=west D (.s34::v) r) (s : Nat) :
    detector.fires (run (Tap.changed x (origin D (v.length+1))) s) ↔
      s+(t+63)=Dock.date D ∧ execute v (Tap.target u)=1 := by
  simp only [west,List.length_cons,tape] at w
  obtain ⟨a,b⟩ := Tap.exchange h w
  rw [show origin D (v.length+1)-1224=origin D v.length by unfold origin;omega] at a b
  exact resume (v:=v) (t:=3489) (k:=t+63) (by omega) a b s

def switched (i : Fin 8) (pre post : List Op) :=
  let v := pre ++ .s34 :: post
  Tap.changed (run (install i v) (3552*pre.length)) (origin (steps v) (post.length+1))

theorem diagnostic (i : Fin 8) (pre post : List Op) (h : execute pre i=Tap.start u) (s : Nat) :
    detector.fires (run (switched i pre post) s) ↔
      s+(3552*pre.length+63)=Dock.date (steps (pre ++ .s34 :: post)) ∧
      execute post (Tap.target u)=1 := by
  obtain ⟨a,b⟩ := through i pre (.s34::post)
  rw [h,List.length_cons] at a
  rw [List.length_cons] at b
  exact exchangeAlarm (t:=3552*pre.length) (by rw [steps,List.length_append,List.length_cons];omega)
    a b s

end Rule30.LampStop.Octave
