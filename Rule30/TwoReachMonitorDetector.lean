import Rule30.TwoReachMonitorMemory

/-!
A finite negative calibration for all-tick physical detection on
the separated loader. The common detector travels at speed −6/13.
It may extend arbitrarily far left and through relative site +8.
The effective exterior radius hypothesis is essential.
-/
namespace Rule30.Two.Reach.Monitor
variable {α : Type} {m : Nat}

def moving (d : Detector) (x : Row) (t : Nat) :=
  d.fires (fun i => run x t (i-↑(6*t/13)))

def probe (d : Detector) (_ : Nat) (x : Row) :=
  decide (∀ i : Fin d.pattern.length, x (d.start+i.val)=d.pattern.get i)

theorem moving_iff (d : Detector) (x : Row) (t : Nat) {w : Nat}
    (visible : d.start+↑d.pattern.length≤(w:Int)) :
    seen w (probe d) x t=true ↔ moving d x t := by
  rw [seen,probe,decide_eq_true_eq]
  unfold moving Detector.fires
  have e (i : Fin d.pattern.length) :
      screen w x t (d.start+i.val)=run x t (d.start+i.val-↑(6*t/13)) :=
    if_pos (by omega)
  simp only [e]

theorem Tape.detector (l : Tape α) (d : Detector)
    (visible : d.start+↑d.pattern.length≤6) :
    ∃ (u : List α) (a : ((l.inspect l.full_width (probe d)).monitor (Orbit.full _)).Advice u),
      u.length≤5 ∧ ∀ x, Device.answer a x=true ↔ ∃ t, moving d (l.row x) t := by
  obtain ⟨u,a,b,g⟩ := l.all_ticks l.full_width (probe d)
  exact ⟨u,a,b,fun x => (g x).trans (exists_congr fun t => moving_iff _ _ t visible)⟩

namespace Separated
variable (l : Separated α)

def meter (f : Nat → Row → Bool) :=
  (l.tape.inspect l.wider f).monitor (Orbit.full _)

theorem all_ticks (f : Nat → Row → Bool) :
    ∃ (u : List α) (a : (l.meter f).Advice u), u.length≤5 ∧
      ∀ x, Device.answer a x=true ↔ ∃ t, seen 9 f (l.row x) t=true := by
  obtain ⟨u,a,b,g⟩ := l.tape.all_ticks l.wider f
  exact ⟨u,a,b,fun x => by rw [← l.physical];exact g x⟩

theorem detector (d : Detector) (visible : d.start+↑d.pattern.length≤9) :
    ∃ (u : List α) (a : (l.meter (probe d)).Advice u), u.length≤5 ∧
      ∀ x, Device.answer a x=true ↔ ∃ t, moving d (l.row x) t := by
  obtain ⟨u,a,b,g⟩ := l.all_ticks (probe d)
  exact ⟨u,a,b,fun x => (g x).trans (exists_congr fun t => moving_iff _ _ t visible)⟩

/-- Any reduction through these effective finite edits would give a
Boolean decision procedure from at most five negative examples.
The examples are fixed for the whole family, independent of x. -/
theorem two_counter (d : Detector) (visible : d.start+↑d.pattern.length≤9)
    (p : α → Ray.Table m) (s : α → Ray.State m)
    (recognizes : ∀ x, Halts (step (p x)) (stopped (p x)) (s x) ↔ ∃ t, moving d (l.row x) t) :
    ∃ (u : List α) (a : (l.meter (probe d)).Advice u), u.length≤5 ∧
      (∀ y∈u, ¬Halts (step (p y)) (stopped (p y)) (s y)) ∧
      ∀ x, Device.answer a x=true ↔ Halts (step (p x)) (stopped (p x)) (s x) := by
  obtain ⟨u,a,b,g⟩ := l.detector d visible
  refine ⟨u,a,b,?_,fun x => (g x).trans (recognizes x).symm⟩
  intro y h z
  exact a.negative y h ((Device.correct a y).mp ((g y).mpr ((recognizes y).mp z)))

end Separated
end Rule30.Two.Reach.Monitor
