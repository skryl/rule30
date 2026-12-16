import Rule30.WatchHeadCanalMeterThirteenSplitLive

/-! Source and observer agree at both positive dates.
The same schedule and slot readings work for all pair assignments. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Meter.Thirteen.Split
open Two (Data)
open Cycle (Miss)

variable {x : Row} {p : Data} {y : Nat → Row} {k : Nat}

theorem lateRead (a : Cycle.Stop y 1) (l : 11≤k) (v : k≤14) :
    Cycle.readAt y k=(current (true,true) k).tape := by
  rw [late _ l]
  have f : k=11 ∨ k=12 ∨ k=13 ∨ k=14 := by omega
  rcases f with rfl|rfl|rfl|rfl
  · exact a.1
  · exact a.2.1
  · exact a.2.2.1
  exact a.2.2.2

theorem earlyRead (a : Cycle.Stop y 0) (l : 11≤k) (v : k≤11) :
    Cycle.readAt y k=(current (false,true) k).tape := by
  rw [show k=11 by omega]
  exact a.2.2.2

theorem Start.assigned (h : Start x p) (q : Data) (s : Covers q k) :
    readAt (history x q) k=(current (choose p q k) k).tape := by
  by_cases u : k<11
  · exact h.boot q u
  rw [readAt,if_neg u,choose,if_neg (by omega)]
  rcases q with ⟨a,b⟩
  cases b
  · rw [continuing _ _ (by omega)]
    exact (h.waiting a).read (by decide) (by omega)
  have w : k≤stop a := s.resolve_right (fun e => Bool.false_ne_true e.symm)
  cases a
  · exact earlyRead (h.sent false).1 (by omega) w
  exact lateRead (h.sent true).1 (by omega) w

theorem Start.agree (h : Start x p) : Aligned (run x) p := by
  intro i u
  have g := h.assigned p u
  simpa only [h.genuine,choose,ite_self] using g

theorem Start.detect (h : Start x p) (q : Data) :
    ((∃t,Cycle.alarm (history x q) t) ↔ halt q) ∧
    (¬halt q → Cycle.Waiting (history x q)) ∧
    (halt q → FirstAt (fun i => hit (history x q i) 0) (13+13*q.1.toNat) ∧
      FirstAt (fun k => CTS.halted (current q k)) (stop q.1) ∧
      Miss (history x q) (time (stop q.1))) := by
  rw [outcome,atBell]
  rcases q with ⟨a,b⟩
  cases b
  · have u := h.waiting a
    exact ⟨iff_of_false (fun ⟨_,e⟩ => u.silent _ e) Bool.false_ne_true,
      fun _ => u,fun e => False.elim (Bool.false_ne_true e)⟩
  have r := h.sent a
  exact ⟨iff_of_true ⟨_,r.2.2.2.2.1⟩ rfl,fun e => False.elim (e rfl),
    fun _ => ⟨h.firstHit a,first a,r.2⟩⟩

theorem Start.result (h : Start x p) :
    Aligned (run x) p ∧ ((∃t,Cycle.alarm (run x) t) ↔ halt p) ∧
    (¬halt p → Cycle.Waiting (run x)) ∧
    (halt p → FirstAt (fun i => hit (run x i) 0) (13+13*p.1.toNat) ∧
      FirstAt (fun k => CTS.halted (current p k)) (stop p.1) ∧
      Miss (run x) (time (stop p.1))) := by
  have d := h.detect p
  rw [h.genuine] at d
  exact ⟨h.agree,d⟩

theorem result (p : Data) :
    Aligned (run (source p)) p ∧
    ((∃t,Cycle.alarm (run (source p)) t) ↔ halt p) ∧
    (¬halt p → Cycle.Waiting (run (source p))) ∧
    (halt p → FirstAt (fun i => hit (run (source p) i) 0) (13+13*p.1.toNat) ∧
      FirstAt (fun k => CTS.halted (current p k)) (stop p.1) ∧
      Miss (run (source p)) (time (stop p.1))) :=
  (mounted p).result

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Meter.Thirteen.Split
