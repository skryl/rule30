import Rule30.ClockAlarmWall

/-!
Fixed detector at ordinary sites −7 through 0. Its input is the
unassisted Rule 30 spacetime diagram, including all intermediate
and future rows. The construction needs a scheduled arrival and a
periodic tail. The detector itself has no schedule.
-/
namespace Rule30.ClockAlarm
open Ruler (frame)

def shift (x : Row) (d : Int) : Row := fun i => x (i+d)

def install (x : Row) (j : Int) (n : Nat) :=
  shift (wall x (seam j n) (deadline n)) (place j n)

def Rings (x : Row) := ∃ t : Nat, Hit (run x t) 0
def First (x : Row) (t : Nat) := Hit (run x t) 0 ∧ ∀ u<t, ¬Hit (run x u) 0

variable {x : Row} {j : Int} {n : Nat} {b : Bool}

theorem translate (x : Row) (d : Int) (t : Nat) (k : Int) :
    run (shift x d) t k = run x t (k+d) := by
  induction t generalizing k with
  | zero => rfl
  | succ t ih =>
    rw [run,run,step,step,ih,ih,ih,show k-1+d=k+d-1 by omega,
      show k+1+d=k+d+1 by omega]

theorem observe (x : Row) (j : Int) (n t : Nat) :
    Hit (run (install x j n) t) 0 ↔
    Hit (run (wall x (seam j n) (deadline n)) t) (place j n) := by
  unfold Hit install
  simp only [translate,show ∀ i : Nat, 0-↑i+place j n=place j n-↑i by intro i;omega]

theorem valid_result (h : Train (frame x n) j b) (align : j%456=0) (clock : n%12=0) :
    (b=false → First (install x j n) (deadline n)) ∧
    (b=true → ∀ t, ¬Hit (run (install x j n) t) 0) := by
  obtain ⟨q,r⟩ := route h align clock
  constructor
  · intro z
    refine ⟨(observe ..).mpr (signal q (r.trans z)),?_⟩
    intro t ht hit
    exact no_early q ht ((observe ..).mp hit)
  intro z t hit
  exact quiet q (r.trans z) t ((observe ..).mp hit)

theorem detects (h : Train (frame x n) j b) (align : j%456=0) (clock : n%12=0) :
    Rings (install x j n) ↔ b=false := by
  obtain ⟨yes,no⟩ := valid_result h align clock
  constructor
  · rintro ⟨t,h⟩
    by_cases e : b=true
    · exact (no e t h).elim
    exact Bool.eq_false_iff.mpr e
  intro e
  exact ⟨_,(yes e).1⟩

theorem intact (x : Row) (j : Int) (n t : Nat) (k : Int) (h : seam j n≤k) :
    run (install x j n) t (k+↑t-place j n) = frame x t k := by
  rw [install,translate,show k+↑t-place j n+place j n=k+↑t by omega]
  exact Ruler.same (wall_high x _ _) t k h

end Rule30.ClockAlarm
