import Rule30.TwoAffineSearch
import Rule30.TwoAffineTime

/-! The search returns the largest guard attainable with the given
readouts and bank updates, over all possible trit dispatches. -/
namespace Rule30.Two.Affine
set_option Elab.async false

namespace Search
open Rule30.Rotor.Front.Pair.Compass.DoubleTape.Three

variable {Q : Type} {d : Nat} {p : Q → Instr Q} {z : Plan Q d}
variable {w : Plan Q d}

def Same (z w : Plan Q d) : Prop := ∀ j,
  (z j).frame=(w j).frame ∧ (z j).ux=(w j).ux ∧ (z j).uy=(w j).uy

def Active (w : Plan Q d) (n : Node d) :=
  n.2.1≠2 ∧ (w n.1).guard n.2.1 n.2.2.1 n.2.2.2=true

theorem same [DecidableEq Q] (p : Q → Instr Q) (z : Plan Q d) :
    Same z (plan p z) := fun _ => ⟨rfl,rfl,rfl⟩

theorem extend_target (e : Same z w) {m : Mask d}
    (h : ∀ i, Active w i → i∈m) (j : Fin (d+1)) {r : State} {a b : Nat} {c : Config Q}
    (k : Target p (w j) r a b c) : Target p (restrict z m j) r a b c := by
  unfold Target at *
  split
  · simpa only [if_pos (by assumption : r=2)] using k
  rename_i g
  rw [if_neg g] at k
  refine ⟨⟨g,decide_eq_true (h (j,r,pos a,pos b) k.1)⟩,?_⟩
  change c=((z j).frame r).atBank a b
  rw [(e j).1]
  exact k.2

theorem option (e : Same z w) (v : Valid p w) {m : Mask d}
    (h : ∀ i, Active w i → i∈m) (i : Node d) (r : Active w i) :
    Good p z m i (((w i.1).dispatch i.2.2.1).value i.2.2.2 i.2.1) := by
  intro a b x y
  have g : (w i.1).enabled i.2.1 a b :=
    ⟨r.1,by rw [x,y];exact r.2⟩
  have s := v i.1 i.2.1 a b g
  unfold Layout.next at s
  rw [x,y] at s
  rw [(e i.1).1,(e i.1).2.1,(e i.1).2.2]
  exact ⟨s.1,extend_target e h (following _) s.2⟩

variable [DecidableEq Q]

theorem greatest (e : Same z w) (v : Valid p w) (i : Node d) (r : Active w i) :
    i∈live p z := by
  apply Prune.keep (viable p z) (Active w) _ (nodes d).length (nodes d) _ i r
  · intro m h n t
    have k := option e v h n t
    unfold viable
    apply decide_eq_true
    generalize (((w n.1).dispatch n.2.2.1).value n.2.2.2 n.2.1)=u at k
    rcases ((show ∀ s : State, s=0 ∨ s=1 ∨ s=2 by decide) u) with rfl|rfl|rfl
    · exact .inl k
    · exact .inr (.inl k)
    exact .inr (.inr k)
  intro n a
  exact complete _ _ _ a.1

theorem admitted (p : Q → Instr Q) (z : Plan Q d) (j : Fin (d+1))
    (q : State) (a b : Nat) :
    (plan p z j).enabled q a b ↔
      ∃ w, Same z w ∧ Valid p w ∧ (w j).enabled q a b := by
  constructor
  · exact fun h => ⟨_,same p z,valid p z,h⟩
  rintro ⟨w,e,v,h⟩
  exact ⟨h.1,decide_eq_true (greatest e v (j,q,pos a,pos b) h)⟩

theorem simulate (e : Same z w) (v : Valid p w) {q : State} {a b : Nat}
    (h : (phase w 0).enabled q a b) :
    (sim (valid p z)).Rel (((phase z 0).frame q).atBank a b)
      ((code (plan p z) q).row (Schedule.input a b)) :=
  launched (valid p z) (prepared _ _ _ _) ((admitted _ _ _ _ _ _).mpr ⟨w,e,v,h⟩)

end Search

end Rule30.Two.Affine
