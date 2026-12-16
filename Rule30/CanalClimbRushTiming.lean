import Rule30.CanalClimbRushBoard

namespace Rule30.CanalClimb.Rush
open Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal
open Packet CanalClimb.Return QueueVeto.Contact

/-- The four single cells have priority in order from west to east. -/
def due (a b c d : Bool) : Option Nat :=
  if a then some 648 else if b then some 674 else if c then some 713
  else if d then some 752 else none

variable {n : Nat} (hn : 0<n) (a b c d : Bool)

include hn in
theorem first : Seen (board n true b c d) n 648 := by
  apply report204 (supplied n true b c d 204 (by decide) (by intros;omega)) hn
  exact prepared n true b c d 204 14 1 (by decide) (by
    cases b <;> cases c <;> cases d <;> decide +kernel)

include hn in
theorem second : Seen (board n false true c d) n 674 := by
  apply report227 c (supplied n false true c d 227 (by decide) (by
    intro j _ hj
    simp [bits,show j≠227 by omega,show j≠232 by omega,show j≠274 by omega])) hn
  exact prepared n false true c d 227 9 (if c then 33 else 1) (by decide) (by
    cases c <;> cases d <;> decide +kernel)

include hn in
theorem third : Seen (board n false false true d) n 713 := by
  apply report232 (supplied n false false true d 232 (by decide) (by
    intro j _ hj
    simp [bits,show j≠232 by omega,show j≠274 by omega])) hn
  exact prepared n false false true d 232 9 1 (by decide) (by cases d <;> decide +kernel)

theorem fourth (n : Nat) : Seen (board n false false false true) n 752 := by
  have h := supplied n false false false true 274 (by decide) (by
    intro j _ hj
    simp [bits,show j≠274 by omega])
  have q : On (board n false false false true) (n+1) := by
    rw [On,show pin (n+1)=point n 274 by unfold pin point;omega]
    exact ⟨h.prefixEq,(pins n false false false true).2.2.2⟩
  rw [Seen,show 403*n+752=date (n+1) by unfold date;omega]
  exact q.alarm

theorem off (n t : Nat) : ¬three (board n false false false false) 0 t ∧
    ¬two (board n false false false false) 0 t := by
  have s (u : Nat) : ¬hit (run (stock (n+1)) u) 0 := by simpa using silent (n+1) 0 u
  rw [blank]
  exact (quiet (background (n+1)) s t).symm

include hn in
theorem timing :
    match due a b c d with
    | some t => Seen (board n a b c d) n t
    | none => ∀ t, ¬three (board n a b c d) 0 t ∧ ¬two (board n a b c d) 0 t := by
  cases a
  · cases b
    · cases c
      · cases d
        · exact off n
        exact fourth n
      exact third hn d
    exact second hn c d
  exact first hn b c d

include hn in
theorem detector :
    ((∃ t,three (board n a b c d) 0 t) ↔ (a || b || c || d)=true) ∧
    ((∃ t,two (board n a b c d) 0 t) ↔ (a || b || c || d)=true) := by
  have g := timing hn a b c d
  have r : (due a b c d).isSome = (a || b || c || d) := by
    cases a <;> cases b <;> cases c <;> cases d <;> rfl
  rw [←r]
  cases f : due a b c d with
  | none =>
    rw [f] at g
    exact ⟨⟨fun ⟨t,k⟩ => False.elim ((g t).1 k),by simp⟩,
      ⟨fun ⟨t,k⟩ => False.elim ((g t).2 k),by simp⟩⟩
  | some t =>
    rw [f] at g
    have a : Seen (board n a b c d) n t := g
    exact ⟨⟨fun _ => rfl,fun _ => ⟨_,a.1.1⟩⟩,⟨fun _ => rfl,fun _ => ⟨_,a.2.1⟩⟩⟩

end Rule30.CanalClimb.Rush
