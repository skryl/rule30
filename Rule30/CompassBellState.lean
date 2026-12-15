import Rule30.CompassBellEvent

/-!
The reader induces an unbounded sequence of designated times
on a single orbit. Neither the size nor the marked phase restricts
the source program.
-/

namespace Rule30.Rotor.Front.Pair.Compass.Bell
open Pulse (Word)
open Plan (Target)
open CTS (Config next halted initial)
open HeadPilot (q)
open Span (Correct covers width)

def State (p : Target) (z : Nat) (c : Config p.prog) (x : Row) :=
  ∃ j, c.phase=phase p j ∧ x=row p z j c.tape

def code (p : Target) (z : Nat) := HeadPilot.install (launch p z 0)
def bound (p : Target) (z : Nat) (w : Word) := 2*(32*launch p z 0 w+1)

theorem encoded (p : Target) (z : Nat) (w : Word) :
    (code p z).row w=row p z 0 w := HeadPilot.encoded _ _

theorem init (p : Target) (z : Nat) (w : Word) :
    State p z (initial p.prog w) ((code p z).row w) := by
  refine ⟨0,?_,encoded ..⟩
  apply Fin.ext
  simp [initial,phase]

theorem support (p : Target) (z : Nat) (w : Word) :
    covers ((code p z).row w) (bound p z w) := by
  rw [encoded]
  exact fun _ h => (Beam.edge (launch p z 0 w)).2 _ (by unfold bound at h; omega)

theorem rotation (p : Target) (j : Nat) :
    ((phase p j).val+1)%p.prog.size=(phase p (j+1)).val := by
  dsimp only [phase]
  rw [Nat.mod_add_mod]

theorem output {p : Target} {z : Nat} {c : Config p.prog} {x : Row} (h : State p z c x) :
    gate x=true ↔ p.marked c := by
  obtain ⟨j,a,rfl⟩ := h
  rw [pulse,Target.marked,a]

theorem correct {p : Target} {z : Nat} {table : Decoder} (u : table z=p) :
    Correct p (State p z) (inspect table) := by
  intro c x B h g
  have t := output h
  obtain ⟨j,a,rfl⟩ := h
  cases c with
  | mk i w =>
    dsimp only at a t g ⊢
    subst i
    cases w with
    | nil =>
      rw [vacant]
      refine ⟨⟨fun _ => rfl,fun _ => rfl⟩,t,fun e => (e rfl).elim,?_⟩
      rw [Ruler.origin]
      exact ⟨j,rfl,rfl⟩
    | cons b w =>
      rw [event p z j b w u g]
      refine ⟨by simp [halted],t,fun _ => Nat.mul_pos (by decide) (progress ..),
        j+1,Fin.ext (rotation p j),?_⟩
      change q.after _ (elapsed p z j b w)=_
      rw [result]
      cases b <;> simp [next,emit]

end Rule30.Rotor.Front.Pair.Compass.Bell
