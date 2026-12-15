import Rule30.TwoAffineSim

/-! An exact correspondence between all elapsed-time deadlines, including
partial instructions. A stopped state reports immediately in this relation. -/
namespace Rule30.Two.Affine
set_option Elab.async false

open Rule30.Rotor.Front.Pair.Compass.DoubleTape.Three
open PairTest (Dispatch Gates Flags tables watch Ready)
open Schedule (loc walk lead limit)

variable {Q : Type} {d i a b : Nat} {p : Q → Instr Q} {z : Plan Q d} {q : State} {u : Row}
variable {c : Config Q}

theorem Rel.by_tick (v : Valid p z) (h : Rel p z c u) (t : Nat) :
    (∃ j≤t, watch.fires (run u j)) ↔ stopped p (iterateSource (step p) c (t/9292)) := by
  induction t using Nat.strongRecOn generalizing c u with
  | ind t ih =>
    by_cases d : stopped p c
    · rw [Two.fixed d]
      exact iff_of_true ⟨0,Nat.zero_le _,h.ready v d⟩ d
    obtain ⟨quiet,w⟩ := h.live v d
    by_cases a : t<9292
    · rw [show t/9292=0 by omega,iterateSource]
      exact iff_of_false (fun ⟨j,lt,g⟩ => quiet j (by omega) g) d
    rw [show t/9292=(t-9292)/9292+1 by omega,iterateSource,←ih _ (by omega) w]
    constructor
    · rintro ⟨j,lt,g⟩
      have l : 9292≤j := by
        apply Nat.le_of_not_lt
        intro r
        exact quiet j (by omega) g
      refine ⟨j-9292,by omega,?_⟩
      rwa [←run_add,Nat.add_sub_of_le l]
    rintro ⟨j,lt,g⟩
    exact ⟨9292+j,by omega,by rwa [run_add]⟩

end Rule30.Two.Affine
