import Rule30.TwoAffineBrief
import Rule30.TwoAffineChoiceTime

/-! An exact correspondence between all elapsed-time deadlines, including
partial instructions. A stopped state reports immediately in this relation. -/
namespace Rule30.Two.Affine.Brief
set_option Elab.async false

open Rule30.Rotor.Front.Pair.Compass.DoubleTape.Three
open PairTest (Dispatch Gates Flags tables watch Ready)
open Schedule (loc walk lead limit)

variable {Q : Type} {d i a b : Nat} {p : Q → Instr Q} {z : Plan Q d} {q : State} {u : Row}
variable {c : Config Q}

theorem Rel.by_tick (v : Valid p z) (h : Rel p z c u) (t : Nat) :
    (∃ j≤t, watch.fires (run u j)) ↔ stopped p (iterateSource (step p) c (t/4444)) := by
  induction t using Nat.strongRecOn generalizing c u with
  | ind t ih =>
    by_cases d : stopped p c
    · rw [Two.fixed d]
      exact iff_of_true ⟨0,Nat.zero_le _,h.ready v d⟩ d
    obtain ⟨quiet,w⟩ := h.live v d
    by_cases a : t<4444
    · rw [show t/4444=0 by omega,iterateSource]
      exact iff_of_false (fun ⟨j,lt,g⟩ => quiet j (by omega) g) d
    rw [show t/4444=(t-4444)/4444+1 by omega,iterateSource,←ih _ (by omega) w]
    constructor
    · rintro ⟨j,lt,g⟩
      have l : 4444≤j := by
        apply Nat.le_of_not_lt
        intro r
        exact quiet j (by omega) g
      refine ⟨j-4444,by omega,?_⟩
      rwa [←run_add,Nat.add_sub_of_le l]
    rintro ⟨j,lt,g⟩
    exact ⟨4444+j,by omega,by rwa [run_add]⟩

theorem same (v : Valid p z) {r : Row} (h : Rel p z c u) (g : Affine.Rel p z c r) (t : Nat) :
    (∃ j≤t, watch.fires (run u j)) ↔ ∃ j≤9292*(t/4444), watch.fires (run r j) := by
  rw [h.by_tick v,g.by_tick v,show 9292*(t/4444)/9292=t/4444 by omega]

namespace Trial
open Choice (plan source valid start after outcome)
open PairTest (clear)
def input (q : State) (a b : Nat) :=
  (code (d:=5) plan q).row (Schedule.input a b)

theorem realizes (q : State) (h : q≠2) (x y : Nat) :
    (sim valid).Rel (start q x y) (input q x y) := by
  rw [←Choice.initial]
  exact launched valid (prepared (d:=5) plan q x y) ⟨h,rfl⟩

theorem switch (x y : Nat) :
    let r := input 1 x y
    (∀ j, clear r j≠r j ↔ j= -2) ∧ (sim valid).Rel (start 0 x y) (clear r) := by
  rw [←Choice.initial]
  exact legitimate valid ⟨by decide,rfl⟩

theorem dates (x y t : Nat) :
    let u := input 1 x y
    ((∃ j≤t, watch.fires (run u j)) ↔ 0<y ∧ 13332≤t) ∧
    ((∃ j≤t, watch.fires (run (clear u) j)) ↔
      x+1<y ∧ 26664*(x+1)+13332≤t) := by
  have a : Rel source (d:=5) plan (start 1 x y) (input 1 x y) := realizes 1 (by decide) x y
  have b : Rel source (d:=5) plan (start 0 x y) (clear (input 1 x y)) := (switch x y).2
  dsimp only
  rw [a.by_tick valid,b.by_tick valid]
  change (stopped source (after (start 1 x y) _) ↔ _) ∧
    (stopped source (after (start 0 x y) _) ↔ _)
  rw [outcome 1 (by decide),outcome 0 (by decide),if_pos rfl,if_neg (by decide : (0:State)≠1)]
  omega

theorem intervention (x y : Nat) (h : 0<y) (k : y≤x+1) :
    let u := input 1 x y
    (∀ j, clear u j≠u j ↔ j= -2) ∧
    watch.fires (run u 13332) ∧ (∀ t<13332, ¬watch.fires (run u t)) ∧
    ¬watch.eventually (clear u) := by
  refine ⟨(switch x y).1,?_,?_,?_⟩
  · obtain ⟨t,le,g⟩ := (dates x y 13332).1.mpr ⟨h,by decide⟩
    have lb := ((dates x y t).1.mp ⟨t,Nat.le_refl _,g⟩).2
    rwa [Nat.le_antisymm le lb] at g
  · intro t lt g
    exact Nat.not_le_of_lt lt ((dates x y t).1.mp ⟨t,Nat.le_refl _,g⟩).2
  rintro ⟨t,g⟩
  exact Nat.not_lt_of_le k ((dates x y t).2.mp ⟨t,Nat.le_refl _,g⟩).1

end Trial

end Rule30.Two.Affine.Brief
