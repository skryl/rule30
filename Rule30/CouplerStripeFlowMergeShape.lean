import Rule30.CouplerStripeFlowMergeEdge

/-! Two ticks after the pulse the opposite alternating phase is
forced through the new guard and its neighbor. Four agreeing cells
recover one earlier cell, giving a sharp bound on the western prefix. -/
namespace Rule30.WriteChain.Select.Bank.Vote.Flow.Merge
open Switch.Register (right Shared)
open Coupler.Stripe (Alt Gate)
attribute [local irreducible] Switch.Register.right
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

open Coupler.Stripe (recover)

variable {x y z : Row} {a : Int} {t : Nat}

structure Shape (y z : Row) (a : Int) (t : Nat) : Prop where
  alt : Alt z
  start : z a=true
  high : Rule30.run y t a=true
  edge : Edge y a t
  guard : Rule30.run y (t+1) (a+1)=false
  east : Rule30.run y (t+1) (a+2)=false
  line : ∀i : Int,i≤a+2 → Rule30.run y (t+2) i=z i

theorem Pulse.shape (p : Pulse x y a t) (e : Edge x a t) (h : Alt z) (u : z a=true) :
    Shape y z a t := by
  have f : Edge y a t := by
    unfold Edge
    rw [p.kept _ (a+1) (by omega),p.kept _ (a+2) (by omega),p.kept _ (a+3) (by omega),
      p.kept _ (a+4) (by omega)]
    exact e
  have g := p.low (t+1) (Nat.le_refl _)
  have b : Rule30.run y (t+1) (a+2)=false := by
    rw [Rule30.run,Rule30.step,Rule30.localRule,show a+2-1=a+1 by omega,
      show a+2+1=a+3 by omega,f.1,f.2.1,f.2.2.1]
    rfl
  have c : Rule30.run y (t+1) (a+3)=true := by
    rw [Rule30.run,Rule30.step,Rule30.localRule,show a+3-1=a+2 by omega,
      show a+3+1=a+4 by omega,f.2.1,f.2.2.1,f.2.2.2]
    rfl
  have r : Rule30.run y (t+2) (a+2)=true := by
    rw [Rule30.run,Rule30.step,Rule30.localRule,show a+2-1=a+1 by omega,
      show a+2+1=a+3 by omega,g,b,c]
    rfl
  rw [show a+2=a+1+1 by omega] at r
  have w := latch p.low (by omega) r
  have d := steady p.low w (by omega) h (by rw [h a,u];rfl)
  rw [show a+1+1=a+2 by omega] at d
  exact ⟨h,u,p.high,f,g,b,d _ (Nat.le_refl _)⟩

theorem Shape.mid (s : Shape y z a t) (i : Int) (l : i≤a-2) :
    Rule30.run y (t+1) i=z i := by
  apply Coupler.Stripe.recover s.alt
  intro j p q
  exact s.line j (by omega)

theorem Shape.west (s : Shape y z a t) (i : Int) (l : i≤a-6) :
    Rule30.run y t i=z i := by
  apply Coupler.Stripe.recover s.alt
  intro j p q
  exact s.mid j (by omega)

end Rule30.WriteChain.Select.Bank.Vote.Flow.Merge
