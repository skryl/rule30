import Rule30.CouplerRankDigit

/-! Classify a change two cells below the head contact. An
alternative parse may fail to exist. Any successful one must
respect the exact rank and digit constraints below. -/
namespace Rule30.Coupler.Rank
open Rotor.Front.Pair.Compass
open Queue.Fast (Clock)
open Queue.Binary (parse age body bits capacity)
open Pulse (Word)

variable {c : Clock} {n m j k : Nat} {z w : Word} {x : Row}
variable {a b p q u v : Bool}

def second (c : Clock) (j : Nat) := c.tap (j+2)=c.tap (j+1)-2

def third (c : Clock) (j : Nat) :=
  c.tap (j+2)=c.tap (j+1)-1 ∧ c.tap (j+3)=c.tap (j+1)-2

theorem location (e : c.E+n=age j z) (h : Rightmost x (c.row n) (c.tap (j+1)-2))
    (r : parse c m x k w=true) : j=k ∧ (second c j ∨ third c j) := by
  have d := address e h r (by omega)
  subst k
  refine ⟨rfl,?_⟩
  have f := c.decreasing (by omega : j+1<j+2)
  have g := c.decreasing (by omega : j+2<j+3)
  have y : c.tap (j+1)-2≤c.tap (j+2) := by
    apply Int.le_of_not_gt
    intro l
    exact noGap h (r:=j+1) l (by omega) (by unfold bits;omega) r
  by_cases z : second c j
  · exact Or.inl z
  unfold second at z
  have s : c.tap (j+1)-2≤c.tap (j+3) := by
    apply Int.le_of_not_gt
    intro l
    exact noGap h (r:=j+2) l (by omega) (by unfold bits;omega) r
  exact Or.inr ⟨by omega,by omega⟩

theorem digits (e : c.E+n=age j (a::b::z)) (h : Rightmost x (c.row n) (c.tap (j+1)-2))
    (r : parse c m x k (p::q::w)=true) :
    j=k ∧ a=p ∧ ((second c j ∧ b≠q) ∨ (third c j ∧ b=q)) := by
  obtain ⟨rfl,f⟩ := location e h r
  have y : c.tap (j+1)-2≤c.d := by unfold Clock.tap;omega
  have g := shared e h r y (by unfold bits;omega : j+2≤bits c m j (p::q::w))
  have s := shared e h r y (by unfold bits;omega : j+3≤bits c m j (p::q::w))
  rw [head] at g
  rw [pair] at s
  rcases f with f|f
  · have i := g.mpr (by unfold second at f;omega)
    refine ⟨rfl,i,Or.inl ⟨f,fun l => ?_⟩⟩
    have v := s.mp ⟨i,l⟩
    have := c.decreasing (by omega : j+2<j+3)
    unfold second at f
    omega
  have v := s.mpr (by have := f.2;omega)
  exact ⟨rfl,v.1,Or.inr ⟨f,v.2⟩⟩

theorem complete (e : c.E+n=age j (a::b::u::z)) (h : Rightmost x (c.row n) (c.tap (j+1)-2))
    (r : parse c m x k (p::q::v::w)=true) :
    j=k ∧ a=p ∧ ((second c j ∧ b≠q) ∨ (third c j ∧ b=q ∧ u≠v)) := by
  obtain ⟨rfl,i,t⟩ := digits e h r
  refine ⟨rfl,i,?_⟩
  rcases t with t|⟨f,l⟩
  · exact Or.inl t
  refine Or.inr ⟨f,l,fun g => ?_⟩
  have y : c.tap (j+1)-2≤c.d := by unfold Clock.tap;omega
  have t := shared e h r y (by simp only [bits,List.length_cons];omega :
    j+4≤bits c m j (p::q::v::w))
  rw [triple] at t
  have := t.mp ⟨i,l,g⟩
  have := c.decreasing (by omega : j+3<j+4)
  have := f.2
  omega

end Rule30.Coupler.Rank
