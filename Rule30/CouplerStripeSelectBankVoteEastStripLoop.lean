import Rule30.CouplerStripeSelectBankVoteFlowEdge

/-! In the left-moving frame a repeating western interval
extends by one site after at most one period. The period at most
doubles since the next site has only two possibilities. -/
namespace Rule30.WriteChain.Select.Bank.Vote.East.Strip
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

open Carrier (ray Agree)
attribute [local irreducible] Carrier.ray

def Loop (x : Row) (i : Int) (t p : Nat) := Agree i (ray x (t+p)) (ray x t)

variable {x : Row} {i : Int} {t p u : Nat}

theorem shift (h : Loop x i t p) (u : Nat) : Loop x i (t+u) p := by
  unfold Loop at *
  rw [show t+u+p=t+p+u by omega,Carrier.add x (t+p),Carrier.add x t u]
  exact h.after _

theorem following (h : Loop x i t p) (l : t≤u) : Loop x i u p := by
  rw [show u=t+(u-t) by omega]
  exact shift h _

theorem double (h : Loop x i t p) : Loop x i t (p+p) := by
  intro j l
  rw [←Nat.add_assoc,shift h p j l,h j l]

theorem widen (h : Loop x i t p) (e : ray x (t+p) (i+1)=ray x t (i+1)) :
    Loop x (i+1) t p := by
  intro j l
  by_cases b : j=i+1
  · rw [b,e]
  exact h j (by omega)

theorem grow (h : Loop x i t p) : Loop x (i+1) (t+p) (p+p) := by
  by_cases e : ray x (t+p) (i+1)=ray x t (i+1)
  · exact shift (double (widen h e)) p
  by_cases g : ray x (t+p+p) (i+1)=ray x (t+p) (i+1)
  · exact double (widen (shift h p) g)
  have f : ray x (t+(p+p)) (i+1)=ray x t (i+1) := by
    rw [←Nat.add_assoc]
    exact (show ∀a b c : Bool,a≠b → b≠c → a=c by decide) _ _ _ g e
  exact shift (widen (double h) f) p

end Rule30.WriteChain.Select.Bank.Vote.East.Strip
