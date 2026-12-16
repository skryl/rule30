import Rule30.ForwardLoomRetryRoute

/-! Clearing the first high suppresses both detectors for this visit.
At the drain command the quiet outcome and the successful outcome
merge exactly, ready for another pulse with the same west control. -/
namespace Rule30.ForwardLoom.Retry
open Bobbin
open HiddenTile.Holly (Phase cost)
open HiddenTile.Holly.Home.Nine

variable {x y : Row} {p : Gate} {k d n t : Nat}

theorem opening (d : Nat) (a : p k=true) : plan d p (7*k)=opcode 5 := by
  rw [probe,a,openGate]

theorem invalid (d k : Nat) (p : Gate) (l : n<7) (q : 0<n) (i : Phase) :
    ¬active (Seven.shifted (plan d p) (7*k) n) i := by
  intro a
  exact (Nat.ne_of_lt (quietAt d (7*k+n) p (by omega))) a.1

theorem silentStart (d k : Nat) (p : Gate) (i : Mode) (q : i≠.e) :
    ¬active (Seven.shifted (plan d p) (7*k) 0) (code i) := by
  rw [Seven.shifted,Nat.add_zero,enabled]
  exact fun a => q a.2

theorem unmarked (d k : Nat) (p : Gate) (i : Mode) (q : i≠.e) (l : n<7) :
    ¬active (Seven.shifted (plan d p) (7*k) n)
      (state (Seven.shifted (plan d p) (7*k)) 0 (code i) n) := by
  by_cases z : n=0
  · subst n
    exact silentStart _ _ _ _ q
  exact invalid _ _ _ l (by omega) _

theorem muted (g : Aligned x (plan d p) (7*k) 4) (a : p k=true) (l : t<stride) :
    ¬found (clear x) t ∧ ¬detector.fires (run (clear x) t) := by
  have z := initial (plan d p) (7*k) 1
  have e : ¬found (clear x) t := by
    intro v
    obtain ⟨n,b,h⟩ := ((Seven.rebased z).decode t).mp (fun u q =>
      (divertedTrace g z (opening d a) _).symm.trans (v u q))
    exact unmarked d k p .d (by decide) (by unfold anchor period at b;unfold stride at l;omega) h
  exact ⟨e,fun u => e (confirmed u)⟩

theorem mutedLevel {i : Mode} (g : Aligned x (plan d p) (7*k) 4) (a : p k=true)
    (h : Aligned y (plan d p) (7*k) (code i)) (q : i≠.e) (l : t<stride) :
    run (clear x) t sensor=run y t sensor := by
  have z := initial (plan d p) (7*k) 1
  rw [divertedTrace g z (opening d a)]
  apply Aligned.trace (Seven.rebased z) (Seven.rebased h)
  intro n e
  have b : n<7 := by unfold period at e;unfold stride at l;omega
  exact iff_of_false (unmarked d k p .d (by decide) b) (unmarked d k p i q b)

theorem rearmed (g : Aligned x (plan d p) (7*k) 4) (a : p k=true)
    (b : op d k=.drain) :
    Aligned (run (clear x) stride) (plan d p) (7*(k+1)) 4 := by
  have e := (advanced g (opening d a)).after 6
  have r : state (plan d p) (7*k+1) (effect (plan d p (7*k)) 1) 6=4 := by
    rw [←Program.dropFirst]
    have z := block d k p .d
    rw [b] at z
    exact z
  rw [r,orbit,←run_add,show 7*k+1+6=7*(k+1) by omega] at e
  exact e

theorem stroke {i : Mode} (g : Aligned x (plan d p) (7*k) (code i)) :
    Aligned (run x stride) (plan d p) (7*(k+1)) (code (action (op d k) i)) := by
  have a := g.after 7
  rw [block,←Nat.mul_succ] at a
  exact a

end Rule30.ForwardLoom.Retry
