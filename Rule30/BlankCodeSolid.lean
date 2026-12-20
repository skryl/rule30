import Rule30.BlankCodeAttain

/-!
The second witness family is even simpler. A solid block with
one hole just inside the eastern end splits into two pairs on
its first tick. The copies survive until their cones touch.
-/
namespace Rule30.BlankCode

variable {m n t : Nat} {w x y : Row} {b d : Int}

variable {s : Row} {c i : Int} {h u v : Nat}
open Center
open Center.Reverse (word short)

variable {S : Int → Prop} {r l : Int}

namespace Equality

def solid (B : Nat) (i : Int) := decide ((0≤i ∧ i<↑B-2) ∨ i=↑B-1)

def ends (B : Nat) (i : Int) := i=0 ∨ i=↑B

variable {B : Nat}

theorem solidSpan (l : 4≤B) : Whole (solid B) 0 (↑B-1) :=
  ⟨⟨decide_eq_true (by omega),fun _ _ => decide_eq_false (by omega)⟩,
    decide_eq_true (by omega),fun _ _ => decide_eq_false (by omega)⟩

theorem divided (l : 4≤B) (i : Int) : step (solid B) i=true ↔
    i= -1 ∨ i=0 ∨ i=↑B-1 ∨ i=↑B := by
  simp only [step,localRule,solid,xorTrue,Bool.or_eq_true,decide_eq_true_eq]
  omega

theorem blankGap (l : 4≤B) : Separated (step (solid B)) (-1) (B-2) := by
  have z : Apart (2+(B-2)) (ends B) := by
    intro i j a b h
    unfold ends at a b
    omega
  refine ⟨ends B,⟨↑B,by omega,Or.inr rfl⟩,2,by omega,⟨Or.inl rfl,z.weaken (by omega),?_,?_⟩,z⟩
  · intro i a j h k
    unfold ends at a
    rw [(divided l _).mpr (by omega),(divided l _).mpr (by omega)]
    rfl
  intro r e
  rw [divided l] at e
  by_cases h : r<2
  · exact ⟨0,Or.inl rfl,by omega,by omega⟩
  exact ⟨↑B,Or.inr rfl,by omega,by omega⟩

theorem solidAt (age : 2≤t) (l : 2*t≤B) :
    Repeated (run (solid B) t) (0-↑t) := by
  have s := blankGap (B:=B) (by omega)
  have q := s.weaken (gap':=2*(t-1)) (by omega)
  have h := q.future ((solidSpan (by omega)).first.after 1) (by omega)
  change Repeated (run (run (solid B) 1) (t-1)) (0-↑(1:Nat)-↑(t-1)) at h
  rwa [←run_add,Nat.add_sub_of_le (by omega),
    show (0:Int)-↑(1:Nat)-↑(t-1:Nat)=0-↑t by omega] at h

end Equality

end Rule30.BlankCode
