import Rule30.CouplerClimbGate
import Rule30.CanalAncestryAlarm

/-! Both alternatives decide the same two fixed vertical alarms after
any number of fresh-link repairs. -/
namespace Rule30.Coupler
open Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal
open Packet
namespace Climb
open QueueVeto.Contact

def edge (d : Int) (n : Nat) := d+123*↑n
def date (n : Nat) := 403*n+310

def Arm (x : Row) (d : Int) (n : Nat) (c : Bool) :=
  Ready (run x (16*n)) (edge d n) c

def sample (x : Row) (d : Int) (n : Nat) :=
  run x (16*n) (edge d n+124)

variable {x : Row} {d : Int} {n : Nat} {c : Bool}

theorem Arm.installed (h : Arm x d n c) : CanalClimb.Installed x d n :=
  Ready.repair h

theorem Arm.lower (h : Arm x d n c) : Lower x d 0 := by
  have g := CanalClimb.through h.installed (Nat.zero_le n)
  simp only [Nat.mul_zero,Int.natCast_zero,Int.mul_zero,Int.add_zero,run] at g
  exact g.1

theorem Arm.report (h : Arm x d n c) (e : sample x d n=c) :
    First x d (date n) ∧ Pulse (run x (date n)) d := by
  obtain ⟨a,p⟩ := Ready.send h e
  have m := deliver a p (3*n)
  rw [show edge d n-41*↑(3*n:Nat)=d by unfold edge;omega] at m
  rw [show date n=16*n+(310+129*(3*n)) by unfold date;omega]
  refine ⟨⟨?_,?_⟩,by rw [run_add];exact m.2⟩
  · rw [run_add];exact m.1.1
  intro i hi
  by_cases f : i<16*n
  · simpa using h.installed.dark 0 i f
  rw [show i=16*n+(i-16*n) by omega,run_add]
  exact m.1.2 _ (by omega)

theorem Arm.off (h : Arm x d n c) (e : sample x d n≠c) : Off x d := by
  intro k t
  by_cases l : t<16*n
  · exact h.installed.dark k t l
  rw [show t=16*n+(t-16*n) by omega,run_add,
      show d-41*↑k=edge d n-41*↑(3*n+k:Nat) by unfold edge;omega]
  exact (Ready.lock h e).1 _ _

theorem Arm.alarm (h : Arm x d n c) (e : sample x d n=c) :
    Onset (three x d) (date n+1) ∧ Onset (two x d) (date n+14) :=
  Ancestry.direct h.lower (h.report e).1 (by unfold date;omega)

theorem Arm.detector (h : Arm x d n c) :
    ((∃ u, three x d u) ↔ sample x d n=c) ∧
    ((∃ u, two x d u) ↔ sample x d n=c) := by
  by_cases e : sample x d n=c
  · exact ⟨⟨fun _ => e,fun _ => ⟨_,(h.alarm e).1.1⟩⟩,
      ⟨fun _ => e,fun _ => ⟨_,(h.alarm e).2.1⟩⟩⟩
  have q (t : Nat) : ¬hit (run x t) d := by simpa using h.off e 0 t
  have m := quiet h.lower q
  exact ⟨⟨fun ⟨i,k⟩ => False.elim ((m i).2 k),fun z => False.elim (e z)⟩,
    ⟨fun ⟨i,k⟩ => False.elim ((m i).1 k),fun z => False.elim (e z)⟩⟩

end Climb
end Rule30.Coupler
