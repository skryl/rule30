import Rule30.CouplerStripeFlowMergeShadow

/-! The forced constant east of the strip is zero. Hence the strip
extends by two cells, and the next cell is low at least once in any
two consecutive ticks. Choose a pulse with a known four-bit east side. -/
namespace Rule30.WriteChain.Select.Bank.Vote.Flow.Merge
open Switch.Register (right Shared)
open Coupler.Stripe (Alt Gate)
attribute [local irreducible] Switch.Register.right
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

def Edge (x : Row) (a : Int) (t : Nat) :=
  Rule30.run x t (a+1)=true ∧ Rule30.run x t (a+2)=false ∧
  Rule30.run x t (a+3)=true ∧ Rule30.run x t (a+4)=false

variable {x z : Row} {a b : Int} {t u g : Nat}

theorem fall (p : Rule30.run x u (a-1)=true) (q : Rule30.run x u a=true) :
    Rule30.run x (u+1) a=false := by
  rw [Rule30.run,Rule30.step,Rule30.localRule,p,q]
  rfl

theorem Scene.low (s : Scene x z a b t g) :
    Dark x (b+2) (t+g+1) := by
  intro u l
  have e : Rule30.run x u (b+2)=Rule30.run x (u+1) (b+2) := by
    have f := s.agree (u:=u-g-1) (v:=u-g) (by omega) (by omega)
    rwa [show u-g-1+g+1=u by omega,show u-g+g+1=u+1 by omega] at f
  cases f : Rule30.run x u (b+2) with
  | false => rfl
  | true =>
    have p : Rule30.run x u (b+2-1)=true := by
      rw [show b+2-1=b+1 by omega,s.strip _ (by omega) _ (by omega),s.alt _,s.late]
      rfl
    rw [fall p f,f] at e
    contradiction

theorem Scene.high (s : Scene x z a b t g) :
    Solid x (b+3) (t+g+1) := by
  intro u l
  have e := s.low (u+1) (by omega)
  rw [Rule30.run,Rule30.step,Rule30.localRule,show b+2-1=b+1 by omega,
    show b+2+1=b+3 by omega,s.low u l,s.strip _ (by omega) (b+1) (by omega),
    s.alt _,s.late] at e
  exact (show ∀v : Bool,((!false) ^^ (false || v))=false → v=true by decide) _ e

theorem Scene.edges (s : Scene x z a b t g) :
    ∃u y,Pulse x y a u ∧ Pulse x y b (u+g) ∧ Edge x a u ∧ Edge x b (u+g) := by
  have w := s.width
  have d := s.apart
  have c : ∃u,t+g+1≤u ∧ Rule30.run x (u+g) (b+4)=false := by
    let v := t+g+1
    cases e : Rule30.run x (v+g) (b+4) with
    | false => exact ⟨v,Nat.le_refl _,e⟩
    | true =>
      refine ⟨v+1,by unfold v;omega,?_⟩
      rw [show v+1+g=v+g+1 by omega]
      exact fall (by rw [show b+4-1=b+3 by omega,s.high _ (by unfold v;omega)]) e
  obtain ⟨u,l,r⟩ := c
  obtain ⟨y,p,q⟩ := s.pulses u (by omega)
  have k : Rule30.run x u (a+4)=false := by
    by_cases f : a+4≤b+1
    · rw [s.strip _ (by omega) _ f,s.alt.four,s.early]
    rw [show a+4=b+2 by omega,s.low _ l]
  refine ⟨u,y,p,q,⟨?_,?_,?_,k⟩,⟨?_,s.low _ (by omega),s.high _ (by omega),r⟩⟩
  · rw [s.strip _ (by omega) _ (by omega),s.alt _,s.early];rfl
  · rw [s.strip _ (by omega) _ (by omega),s.alt.two,s.early]
  · rw [s.strip _ (by omega) _ (by omega),show a+3=a+1+2 by omega,
      s.alt.two,s.alt _,s.early];rfl
  rw [s.strip _ (by omega) _ (by omega),s.alt _,s.late];rfl

end Rule30.WriteChain.Select.Bank.Vote.Flow.Merge
