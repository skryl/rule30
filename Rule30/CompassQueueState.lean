import Rule30.CompassQueueEvent

/-!
The cyclic source control is read from the head address. Every
accepting command on an installed state is uniquely determined,
including its waiting time. The state after a nonterminal command
satisfies the same relation for the literal next CTS configuration.
-/

namespace Rule30.Rotor.Front.Pair.Compass.Queue
open CTS (Program Config next halted)

def State {p : Program} (c : Config p) (x : Row) :=
  ∃ j, c.phase=phase p j ∧ x=install p j c.tape

def ticks (d : Nat) (x : Row) (t : Nat) := (board d x).P*t

theorem rotation (p : Program) (j : Nat) :
    ((phase p j).val+1)%p.size=(phase p (j+3)).val := by
  dsimp only [phase]
  rw [Nat.mod_add_mod,show (j+3)/3=j/3+1 by omega]

theorem fixedClock {p : Program} {c : Config p} {x : Row} (h : State c x) :
    board (data p).length x=panel p ∧ 0<(panel p).P := by
  obtain ⟨j,_,rfl⟩ := h
  exact ⟨(hardware ..).1,(panel p).e.positive (panel p).i⟩

theorem command {p : Program} {c : Config p} {x : Row} (h : State c x) :
    ∃ b t, 0<t ∧
      (∀ d u, Event p.size (data p).length x d u ↔ d=b ∧ u=t) ∧
      (b=true ↔ halted c) ∧
      (b=false → State (next c) (Ruler.frame x (ticks (data p).length x t))) := by
  obtain ⟨j,a,rfl⟩ := h
  cases c with
  | mk i w =>
    dsimp only at a ⊢
    subst i
    cases w with
    | nil =>
      refine ⟨true,skip j false,positive ..,last p j,⟨fun _ => rfl,fun _ => rfl⟩,?_⟩
      intro g;contradiction
    | cons b w =>
      refine ⟨false,cost p j b w,(crossed ..).1,step p j b w,?_,?_⟩
      · simp [halted]
      intro _
      refine ⟨j+3,?_,?_⟩
      · apply Fin.ext
        exact rotation p j
      rw [ticks,(hardware ..).1]
      change (panel p).after _ _=_
      rw [result]
      cases b <;> simp [next,production]

end Rule30.Rotor.Front.Pair.Compass.Queue
