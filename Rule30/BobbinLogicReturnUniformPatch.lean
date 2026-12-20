import Rule30.BobbinLogicReturnUniformBase

/-! The five corrections have disjoint domains on depth-three
addresses. The combined correction changes neither component of
the signature. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Return.Uniform
open Branch (Match Node matchValid)
open Action (act)
set_option Elab.async false

structure Patch (n : Nat) (c : Digit → Tape) (u : Tape) : Prop where
  signature : Match u []
  on : ∀ i s, s.length = n → act u (point i++s) = point i++act (c i) s
  off : ∀ a b d s, (a ≠ 0 ∨ b ≠ 0) → s.length = n →
    act u (a::b::d::s) = a::b::d::s

variable {n : Nat} {c f : Digit → Tape}

def batch (u : Digit → Tape) := u 0 ++ u 1 ++ u 2 ++ u 3 ++ u 4

theorem assemble {u : Digit → Tape} (mu : ∀ i, Match (u i) [])
    (atPoint : ∀ i, Node n (point i) (c i) (u i)) : Patch n c (batch u) := by
  have v := matchValid 0
  have eq (i j : Digit) (s : Tape) (l : s.length = n) :
      act (u i) (point j++s) = point j++(if j=i then act (c i) s else s) := by
    rw [atPoint i (point j) _ rfl l]
    simp [point]
  constructor
  · exact v.both (v.both (v.both (v.both (mu 0) (mu 1)) (mu 2)) (mu 3)) (mu 4)
  · intro i s l
    have e : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 := by decide +revert
    rcases e with rfl|rfl|rfl|rfl|rfl <;>
      simp (config := { decide := true }) only [batch, Action.append,
        eq _ _ _ l,eq _ _ _ ((Action.length ..).trans l), if_true, if_false]
  · intro a b d s out l
    have keep (i : Digit) : act (u i) (a::b::d::s) = a::b::d::s := by
      have different : [a,b,d] ≠ point i := by
        intro e
        simp only [point,List.cons.injEq] at e
        exact out.elim (fun g => g e.1) (fun g => g e.2.1)
      change act _ ([a,b,d]++s) = _
      rw [atPoint i [a,b,d] _ rfl l, if_neg different]
      rfl
    simp only [batch,Action.append,keep]

theorem patches {c' : Digit → Tape} (h : ∀ i, ∃ c u, Match u [] ∧ Node n (point i) c u ∧
    Branch.Same n (c++f i) (c' i)) :
    ∃ c u, Patch n c u ∧ ∀ i, Branch.Same n (c i++f i) (c' i) := by
  let c i := Classical.choose (h i)
  have k (i : Digit) := Classical.choose_spec (h i)
  let u i := Classical.choose (k i)
  have g (i : Digit) := Classical.choose_spec (k i)
  exact ⟨c, batch u, assemble (fun i => (g i).1) (fun i => (g i).2.1), fun i => (g i).2.2⟩

end Rule30.ForwardLoom.Bobbin.Fifo.Return.Uniform
