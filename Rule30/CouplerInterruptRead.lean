import Rule30.CouplerInterruptCompare
import Rule30.WatchHeadCanalFrontierWindow
import Rule30.CanalAncestryAlarm

/-! Setting a constant at site 122 either sends on a matching
endogenous bit at 108 or preserves the whole continuing row. -/
namespace Rule30.Coupler
open Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal
open Packet
namespace Interrupt

def select (x : Row) (d : Int) (v : Bool) : Row :=
  fun i => if i=d+122 then v else x i

variable {x : Row} {d : Int} {v : Bool}

theorem Two.pass (h : Two x d) (e : x (d+108)≠v) : select x d v=x := by
  have q : v=x (d+122) := by
    rw [h.opposite]
    cases v <;> cases s : x (d+108) <;> simp [s] at *
  funext i
  by_cases a : i=d+122 <;> simp [select,a,q]

theorem Two.trigger (h : Two x d) (e : x (d+108)=v) :
    select x d v=change x d 122 := by
  funext i
  by_cases a : i=d+122 <;> simp [select,change,a,h.opposite,e]

theorem Two.waiting (h : Two x d) (n : Nat) :
    ∀ t<804+129*n, ¬hit (run x t) (d-41*↑n) := by
  have k : CanalClimb.Installed x d 2 := by
    rw [CanalClimb.Installed,show d+123*↑(2:Nat)=d+246 by omega]
    exact h
  have l : Lower (run x 32) (d+246) 0 := h.1
  intro t u
  by_cases a : t<32
  · exact k.dark n t a
  have g := Frontier.standard l (n+5) (t-32) (by omega)
  rw [show d+246-41*↑(n+5+1:Nat)=d-41*↑n by omega,←run_add,
    show 32+(t-32)=t by omega] at g
  exact g

theorem Two.read (h : Two x d) (v : Bool) (n : Nat) :
    (First (select x d v) (d-41*↑n) (401+129*n) ∧
      Pulse (run (select x d v) (401+129*n)) (d-41*↑n)) ↔ x (d+108)=v := by
  constructor
  · intro a
    apply Classical.byContradiction
    intro e
    rw [h.pass e] at a
    exact h.waiting n _ (by omega) a.1.1
  intro e
  rw [h.trigger e]
  exact deliver h.toggle.1 h.toggle.2 n

theorem Two.detector (h : Two x d) (u : Off x d) (v : Bool) (n : Nat) :
    (∃ t, hit (run (select x d v) t) (d-41*↑n)) ↔ x (d+108)=v := by
  constructor
  · rintro ⟨t,f⟩
    apply Classical.byContradiction
    intro e
    rw [h.pass e] at f
    exact u n t f
  intro e
  exact ⟨_,((h.read v n).mpr e).1.1⟩

end Interrupt
end Rule30.Coupler
