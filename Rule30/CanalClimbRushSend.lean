import Rule30.CanalClimbRushFront

namespace Rule30.CanalClimb.Rush
open Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal
open Packet CanalClimb.Return QueueVeto.Contact

open Plan.Packed (join)

variable {x : Row} {n s w t z : Nat}

theorem Source.left (h : Source x n s) :
    Lower (run x (16*n)) (edge n) 0 := by
  have l := h.space
  intro i
  rw [h.same _ (by unfold edge point;omega),last,lower]

theorem Source.cap (h : Source x n s) :
    Has (run x (16*n)) (edge n+1) (s-1) idle := by
  intro i hi
  rw [h.same _ (by unfold edge point;omega),last,upper]

theorem Source.window (h : Source x n s) (f : Has (run x (16*n)) (edge n+s) w z) :
    Has (run x (16*n)) (edge n+1) (s-1+w) (join 1 (s-1) idle z) := by
  have l := h.space
  apply h.cap.append
  rwa [show edge n+1+↑(s-1:Nat)=edge n+s by omega]

theorem Source.repaired (h : Source x n s) : Installed x 0 n := by
  have l := h.space
  unfold Installed
  rw [Int.zero_add]
  constructor
  · exact h.left
  exact h.cap.replace (m:=93) (b:=(stage 0).word) (by omega) (by decide +kernel)

theorem Source.alarm (h : Source x n s)
    (u : trace (run x (16*n)) (edge n) 0 t)
    (a : Pulse (run (run x (16*n)) t) (edge n)) (l : 16≤t) :
    Onset (three x 0) (403*n+t+1) ∧ Onset (two x 0) (403*n+t+14) := by
  have c := (deliver u a (3*n)).1
  rw [show edge n-41*↑(3*n:Nat)=0 by unfold edge;omega] at c
  have first : First x 0 (403*n+t) := by
    rw [show 403*n+t=16*n+(t+129*(3*n)) by omega]
    refine ⟨by rw [run_add];exact c.1,?_⟩
    intro i hi
    by_cases e : i<16*n
    · simpa using h.repaired.dark 0 i e
    rw [show i=16*n+(i-16*n) by omega,run_add]
    exact c.2 _ (by omega)
  have g : Lower x 0 0 := by
    have v := h.repaired
    have a := through v (Nat.zero_le n)
    simpa only [Nat.mul_zero,Int.natCast_zero,Int.mul_zero,Int.add_zero,run] using a.1
  exact Ancestry.direct g first (by omega)

end Rule30.CanalClimb.Rush
