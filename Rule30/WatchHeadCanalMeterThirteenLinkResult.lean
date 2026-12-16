import Rule30.WatchHeadCanalMeterThirteenLinkSwitch

import Rule30.WatchHeadCanalMeterThirteenLinkRead

/-! An autonomous two-input sender whose first local empty command
causes the same vertical signal at a distant fixed site. Each of
the two generated slots is individually necessary. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Meter.Thirteen.Link
open Two (Data)
open Cycle (date)

variable {x : Row} {n : Nat} {p : Data} {q : Case}

theorem quiet (h : Start x (bearing n) (data q)) (u : q.val≠3) :
    Quiet (history q x (bearing n)) := by
  let y := history q x (bearing n)
  have low (i : Nat) : Lower (y i) 41 (10+i) := by
    have r := Fork.westward (stays h u i).1 (distance n+1)
    rw [show bearing n-41*↑(distance n+1:Nat)=41 by unfold bearing distance;omega] at r
    exact r.phase (by unfold distance;omega)
  have sane (i : Nat) : Lower (y i) 0 (11+i) ∧ ¬hit (y i) 0 :=
    ⟨(low i).west.phase (by omega),(low i).behind⟩
  exact ⟨fun j => live (fun i _ => sane i) (rest (low _)),fun j => rest (low _),
    fun _ => Cycle.dormant (fun i _ => (sane i).1 3)⟩

theorem veto (h : Start x (bearing n) (true,true)) (i : Fin 5) :
    Quiet (history (test i) x (bearing n)) := by
  have c : ∀j : Fin 5,data (test j)=(true,true) := by decide +kernel
  exact quiet (by rw [c];exact h) (by unfold test;simp;omega)

theorem off (h : Start x (bearing n) p) (a : Two.positive p=false) :
    Quiet (run x) := by
  rw [←real x (bearing n) p]
  exact quiet (by rw [dataCase];exact h) (index a)

theorem correct (h : Start x (bearing n) p) :
    Aligned (run (near x (bearing n))) p ∧
    ((∃t,Cycle.alarm (run x) t) ↔ Cycle.halt p) ∧
    (¬Cycle.halt p → Quiet (run x)) ∧
    (Cycle.halt p → Cycle.Miss (run (near x (bearing n))) 21 ∧
      Report (run x) (lap n) ∧
      Report (toggle (run x) (lap n) false) (lap n+1)) := by
  refine ⟨h.origin.aligned,?_⟩
  rw [Cycle.outcome]
  cases e : Two.positive p
  · have q := off h e
    exact ⟨iff_of_false (fun ⟨_,b⟩ => q.2.2 _ b) (by decide),fun _ => q,
      fun b => False.elim (Bool.false_ne_true b)⟩
  have v : p=(true,true) := by
    rcases p with ⟨a,b⟩;cases a <;> cases b <;> first | rfl | contradiction
  subst p
  have g := sent h
  exact ⟨iff_of_true ⟨_,g.2.2.2.2.2.2.2.1⟩ rfl,fun b => False.elim (b rfl),
    fun _ => ⟨h.origin.stop.2,g,select h false⟩⟩

theorem remote (h : Start x (bearing n) (true,true)) :
    Released x (lap n+1) ∧ Cycle.Miss (run x) (21+1677*(n+1)) ∧
      Cycle.Miss (toggle (run x) (lap n) false) (34+1677*(n+1)) := by
  have a := dock h.line
  have b : Admitted x := ⟨a.1,.inr ⟨22,by decide,a.2⟩⟩
  have r := sent h
  obtain ⟨i,e,u⟩ := b.released r.2.2.2.1
  rw [show lap n+1=i by unfold date at *;omega,
    show 21+1677*(n+1)=date (lap n)+13 by unfold date lap;omega,
    show 34+1677*(n+1)=date (lap n+hold false)+13 by unfold date lap hold;simp;omega]
  exact ⟨u,r.2.2.2.2,(select h false).2.2.2.2⟩

theorem result (n : Nat) (p : Data) :
    let x := source n p
    Aligned (run (near x (bearing n))) p ∧
    ((∃t,Cycle.alarm (run x) t) ↔ Cycle.halt p) ∧
    (¬Cycle.halt p → Quiet (run x)) ∧
    (Cycle.halt p → Cycle.Miss (run (near x (bearing n))) 21 ∧
      Report (run x) (lap n) ∧
      Report (toggle (run x) (lap n) false) (lap n+1)) :=
  correct (mounted n p)

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Meter.Thirteen.Link
