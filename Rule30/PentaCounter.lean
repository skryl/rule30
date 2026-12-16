import Rule30.PentaCounterStep
import Rule30.PentaDeterminism

/-! Any finite two-counter program uses one fixed alphabet and one
fixed legal controller. Every reachable tape is a full instruction
boundary, the nonempty second half of a test, or the empty tape
following a genuine halt. -/
namespace Rule30.Penta.Counter
set_option Elab.async false

variable {Q : Type} {p : Program Q} {s : Two.Config Q} {u v : Tape Q}

def state (p : Program Q) (s : Two.Config Q) (n : Nat) :=
  iterateSource (Two.step p) s n

theorem state_next (p : Program Q) (s : Two.Config Q) (n : Nat) :
    state p s (n+1) = Two.step p (state p s n) := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih => exact ih (Two.step p s)

inductive Position (p : Program Q) (s : Two.Config Q) : Tape Q → Prop where
  | full (n : Nat) : Position p s (input (state p s n))
  | test {w : Tape Q} (n : Nat) (hne : w ≠ [])
      (b : Cycle (controller p) w (input (state p s n))) : Position p s w
  | empty (h : Halts (Two.step p) (Two.stopped p) s) : Position p s []

theorem Position.nextCycle (h : Position p s u) :
    ∃ z, Cycle (controller p) u z ∧ Position p s z := by
  cases h with
  | empty e => exact ⟨[],Cycle.plain (.nil _) (.nil _),.empty e⟩
  | test n _ b => exact ⟨_,b,.full n⟩
  | full n =>
    by_cases e : Two.stopped p (state p s n)
    · exact ⟨_,finish e,.empty ⟨n,e⟩⟩
    have t := instruction e
    unfold Instruction at t
    rw [←state_next] at t
    rcases t with h|⟨w,l,a,b⟩
    · exact ⟨_,h,.full (n+1)⟩
    exact ⟨w,a,.test (n+1) l b⟩

theorem Position.follow (r : Reaches (controller p) u v) (h : Position p s u) :
    Position p s v := by
  induction r with
  | refl => exact h
  | step a _ ih =>
    obtain ⟨_,b,c⟩ := h.nextCycle
    exact ih (Cycle.unique (legal p) b a ▸ c)

theorem reached (r : Reaches (controller p) (input s) v) : Position p s v :=
  Position.follow r (.full 0)

theorem Position.done (h : Position p s u) (e : u=[]) :
    Halts (Two.step p) (Two.stopped p) s := by
  cases h with
  | empty h => exact h
  | test _ l _ => exact False.elim (l e)
  | full n => exact False.elim (input_ne _ e)

theorem progress (p : Program Q) (s : Two.Config Q) (v : Tape Q)
    (r : Reaches (controller p) (input s) v) (_ : v ≠ []) :
    ∃ z, Cycle (controller p) v z := by
  obtain ⟨z,k,_⟩ := (reached r).nextCycle
  exact ⟨z,k⟩

theorem correct (p : Program Q) (s : Two.Config Q) :
    Reaches (controller p) (input s) [] ↔ Halts (Two.step p) (Two.stopped p) s :=
  ⟨fun h => (reached h).done rfl, complete⟩

end Rule30.Penta.Counter
