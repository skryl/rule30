import Rule30.CouplerStripeHaloMarks

/-! The spacing update uses a physical bit from the preceding tick.
The same operation immediately re-enters with its input cleared on
the long-span branch. -/
namespace Rule30.WriteChain.Halo
open Strip
open Rule30.Coupler
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

variable {x : Row} {i r n : Nat} {c : Bool}

private theorem stable (h : ∀j≤(2:Int)*↑i,x j=stripe j) :
    ∀j≤(2:Int)*↑i,step x j=stripe j := by
  intro j l
  by_cases p : j=2*↑i
  · rw [p,step,h _ (by omega),h _ (by omega),alternating.left,high]
    rfl
  rw [step,h _ (by omega),h _ l,h _ (by omega)]
  exact congrFun alternating.stable _

theorem Mark.relay (h : Mark x i c false) :
    let a : Int := 2*↑i+2
    step x (a+1)=c ∧ step x a=c ∧
    run x 2 a=(!step x (a+1)) ∧ (∀j<a,run x 2 j=stripe j) ∧
    (c=true → Mark (run x 2) i false false) := by
  let z : Int := 2*↑i
  have a : step x (z+1)=true := by
    rw [step,Int.add_sub_cancel,h.1 _ (by omega),high,
      show z+1+1=z+2 by omega,h.2.1,h.2.2.1]
    rfl
  have b : step x (z+2)=c := by
    rw [step,show z+2-1=z+1 by omega,show z+2+1=z+3 by omega,h.2.1,h.2.2.1,h.2.2.2.1]
    cases c <;> rfl
  have d : step x (z+3)=c := by
    rw [step,show z+3-1=z+2 by omega,show z+3+1=z+4 by omega,h.2.2.1,h.2.2.2.1,h.2.2.2.2]
    cases c <;> rfl
  have u : step (step x) (z+1)=false := by
    rw [step,Int.add_sub_cancel,stable h.1 _ (by omega),high,a]
    rfl
  have v : step (step x) (z+2)=(!c) := by
    rw [step,show z+2-1=z+1 by omega,show z+2+1=z+3 by omega,a,b,d]
    cases c <;> rfl
  dsimp only
  rw [show (2:Int)*↑i+2+1=z+3 by dsimp [z];omega,d]
  refine ⟨rfl,b,v,?_,?_⟩
  · intro j l
    by_cases p : j≤2*↑i
    · exact stable (stable h.1) j p
    rw [show j=2*↑i+1 by omega,low]
    exact u
  intro e
  rw [e] at b d v
  refine ⟨stable (stable h.1),u,v,?_,?_⟩
  · change step (step x) (z+3)=false
    rw [step,show z+3-1=z+2 by omega,b,d]
    rfl
  change step (step x) (z+4)=false
  rw [step,show z+4-1=z+3 by omega,d,step,step,
    show z+4-1=z+3 by omega,show z+4+1-1=z+4 by omega,h.2.2.2.1,h.2.2.2.2,e]
  cases x (z+4+1) <;> rfl

theorem Mark.feedback (h : Mark x i c false) (g : Rim x r) (e : r=2*i+2+n) :
    Span x n ∧ step x (2*↑i+3)=c ∧
    (Span (run x 2) (n+2) ↔ step x (2*↑i+3)=true) := by
  obtain ⟨a,_,d,p,b⟩ := h.relay
  rw [show (2:Int)*↑i+2+1=2*↑i+3 by omega] at a d
  refine ⟨h.span g e,a,?_,?_⟩
  · rintro ⟨j,s,f,u,l⟩
    have q := g.future 2
    have w : s=r+2 := by
      rcases Nat.lt_trichotomy s (r+2) with v|v|v
      · exact False.elim (q.1 (u.2 _ (by omega)))
      · exact v
      exact False.elim (u.1 (q.2 _ (by omega)))
    have k := f.2
    rw [show (↑j:Int)=2*↑i+2 by omega,d,alternating.two,high] at k
    cases m : step x (2*↑i+3) <;> rw [m] at k
    · contradiction
  intro u
  exact (b (a.symm.trans u)).span (g.future 2) (by omega)

end Rule30.WriteChain.Halo
