import Rule30.BlankCodeSharp

/-!
Sharpness for arbitrarily large spans. From the finite word
(100)^(2n)11, tick two consists of two disjoint pairs of highs.
Their forward cones touch at age 3n+3, giving exact equality
in the bound 2t ≤ B+4.
-/
namespace Rule30.BlankCode

variable {m n t : Nat} {w x y : Row} {b d : Int}

variable {s : Row} {c i : Int} {h u v : Nat}
open Center
open Center.Reverse (word short)

variable {S : Int → Prop} {r l : Int}

namespace Equality

def seed (n : Nat) (i : Int) := decide ((0≤i ∧ i≤3*↑n ∧ i%3=0) ∨ i=3*↑n+1)

def firstRow (n : Nat) (i : Int) := decide ((-1≤i ∧ i≤3*↑n) ∨ i=3*↑n+2)

def starts (n : Nat) (i : Int) := i=0 ∨ i=3*↑n+4

theorem edges (n : Nat) : Whole (seed n) 0 (3*↑n+1) :=
  ⟨⟨decide_eq_true (by omega),fun _ _ => decide_eq_false (by omega)⟩,
    decide_eq_true (by omega),fun _ _ => decide_eq_false (by omega)⟩

theorem xorTrue (a b : Bool) : (a ^^ b)=true ↔ ¬ (a=true ↔ b=true) := by cases a <;> cases b <;> decide

theorem first (n : Nat) : step (seed n)=firstRow n := by
  funext i
  apply Bool.eq_iff_iff.mpr
  simp only [step,localRule,seed,firstRow,xorTrue,Bool.or_eq_true,decide_eq_true_eq]
  omega

theorem second (n : Nat) (i : Int) : run (seed n) 2 i=true ↔
    i= -2 ∨ i= -1 ∨ i=3*↑n+2 ∨ i=3*↑n+3 := by
  change step (step (seed n)) i=true ↔ _
  rw [first]
  simp only [step,localRule,firstRow,xorTrue,Bool.or_eq_true,decide_eq_true_eq]
  omega

theorem spaced (n : Nat) : Separated (run (seed n) 2) (-2) (3*n+2) := by
  have z : Apart (2+3*n+2) (starts n) := by
    intro i j a b h
    unfold starts at a b
    omega
  refine ⟨starts n,⟨3*↑n+4,by omega,Or.inr rfl⟩,2,by omega,
    ⟨Or.inl rfl,z.weaken (by omega),?_,?_⟩,z⟩
  · intro i a j l h
    unfold starts at a
    rw [(second _ _).mpr (by omega),(second _ _).mpr (by omega)]
    rfl
  intro r e
  rw [second] at e
  by_cases h : r<2
  · exact ⟨0,Or.inl rfl,by omega,by omega⟩
  exact ⟨3*↑n+4,Or.inr rfl,by omega,by omega⟩

theorem last (n t : Nat) (l : 2<t) (h : 2*t≤3*n+6) :
    Repeated (run (seed n) t) (0-↑t) := by
  have a := (spaced n).weaken (gap':=2*(t-2)) (by omega)
  have g := a.future ((edges n).first.after 2) (by omega)
  rwa [←run_add,Nat.add_sub_of_le (by omega),
    show (0:Int)-↑(2:Nat)-↑(t-2:Nat)=0-↑t by omega] at g

theorem attain (n : Nat) :
    Whole (seed (2*n)) 0 (6*↑n+1) ∧ Repeated (run (seed (2*n)) (3*n+3)) (0-↑(3*n+3)) := by
  rw [show (6:Int)*↑n+1=3*↑(2*n:Nat)+1 by omega]
  exact ⟨edges _,last _ _ (by omega) (by omega)⟩

end Equality

end Rule30.BlankCode
