import Rule30.WatchHeadCanalRun

/-! A repair step advances the phase-11 boundary by 41 sites in
53 ticks. A course may have any finite number of steps. Each step
begins with a genuinely incomplete link. -/
namespace Rule30.MovingLink.Course
open Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal

structure Link (x : Row) (d : Int) : Prop where
  damaged : ¬Lower x (d+41) 10
  quiet : trace x d 11 53
  next : Lower (run x 53) (d+41) 11

def Steps (x : Row) (d : Int) (r : Nat) :=
  ∀ j<r, Link (run x (53*j)) (d+41*↑j)

variable {x : Row} {d : Int} {r k : Nat}

theorem Steps.dark (h : Steps x d r) (n t : Nat) (l : t<53*r) :
    ¬hit (run x t) (d-41*↑n) := by
  let j := t/53
  have a := (h j (by unfold j;omega)).quiet.dark (j+n) (t%53) (by omega)
  rwa [←run_add,show 53*j+t%53=t by unfold j;omega,
    show d+41*↑j-41*↑(j+n:Nat)=d-41*↑n by omega] at a

theorem Steps.silent (h : Steps x d r)
    (u : Off (run x (53*r)) (d+41*↑r)) : Off x d := by
  intro n t
  by_cases l : t<53*r
  · exact h.dark _ _ l
  have a := u (r+n) (t-53*r)
  rwa [←run_add,Nat.add_sub_of_le (by omega : 53*r≤t),
    show d+41*↑r-41*↑(r+n:Nat)=d-41*↑n by omega] at a

theorem Steps.arrival (h : Steps x d r)
    (q : trace (run x (53*r)) (d+41*↑r) 11 k)
    (u : Pulse (run (run x (53*r)) k) (d+41*↑r)) (n : Nat) :
    First x (d-41*↑n) (53*r+k+129*(r+n)) ∧
      Pulse (run x (53*r+k+129*(r+n))) (d-41*↑n) := by
  have w := deliver q u (r+n)
  rw [show d+41*↑r-41*↑(r+n:Nat)=d-41*↑n by omega] at w
  rw [Nat.add_assoc,run_add]
  refine ⟨⟨?_,?_⟩,w.2⟩
  · rw [run_add]
    exact w.1.1
  intro i l
  by_cases a : i<53*r
  · exact h.dark n _ a
  rw [show i=53*r+(i-53*r) by omega,run_add]
  exact w.1.2 _ (by omega)

end Rule30.MovingLink.Course
