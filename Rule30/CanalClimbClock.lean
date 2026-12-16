import Rule30.CanalClimbPin
import Rule30.CanalAncestryAlarm

/-! A single bit decides whether a packet comes back across every
fresh link. The clock at zero is checked from tick zero onward. -/
namespace Rule30.CanalClimb.Return
open Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal
open Packet
open QueueVeto.Contact

def date (n : Nat) := 403*n+349

variable {x : Row} {n : Nat}

theorem On.station (h : On x n) (k : Nat) :
    Pulse (run x (16*n+349+129*k)) (edge n-41*↑k) := by
  rw [run_add]
  exact (h.launch.2.arrival k).2

theorem On.report (h : On x n) :
    First x 0 (date n) ∧ Pulse (run x (date n)) 0 := by
  have p := h.launch.2
  rw [run_add] at p
  have m := deliver h.launch.1 p (3*n)
  rw [show edge n-41*↑(3*n:Nat)=0 by unfold edge;omega] at m
  rw [show date n=16*n+(349+129*(3*n)) by unfold date;omega]
  refine ⟨⟨?_,?_⟩,by rw [run_add];exact m.2⟩
  · rw [run_add];exact m.1.1
  intro i l
  by_cases g : i<16*n
  · simpa using h.repaired.dark 0 i g
  rw [show i=16*n+(i-16*n) by omega,run_add]
  exact m.1.2 _ (by omega)

theorem background (n : Nat) : Lower (stock n) 0 0 := (finite _ _ _).1

theorem On.alarm (h : On x n) :
    Onset (three x 0) (date n+1) ∧ Onset (two x 0) (date n+14) := by
  have q : Lower x 0 0 := by
    intro i
    rw [h.1 _ (by unfold pin;omega),background]
  exact Ancestry.direct q h.report.1 (by unfold date;omega)

theorem silent (n : Nat) : Off (stock n) 0 := by
  intro k t
  by_cases l : t<16*n
  · exact (installed _ _ _).dark k t l
  rw [show t=16*n+(t-16*n) by omega,run_add,finish,
      show 0-41*↑k=edge n-41*↑(3*n+k:Nat) by unfold edge;omega]
  exact low _ _ _

theorem disabled (n t : Nat) : ¬three (stock n) 0 t := by
  have s (u : Nat) : ¬hit (run (stock n) u) 0 := by simpa using silent n 0 u
  exact (quiet (background n) s t).2

theorem detector (n : Nat) (v : Bool) :
    (∃ u, three (input n v) 0 u) ↔ v=true := by
  cases v with
  | false =>
    rw [untouched]
    exact ⟨fun ⟨t,h⟩ => False.elim (disabled _ _ h),by simp⟩
  | true => exact ⟨fun _ => rfl,fun _ => ⟨_,(raised n).alarm.1.1⟩⟩

theorem changed (n : Nat) (j : Int) :
    input n false j≠input n true j ↔ j=pin n := by
  by_cases h : j=pin n <;> simp [input,h]

end Rule30.CanalClimb.Return
