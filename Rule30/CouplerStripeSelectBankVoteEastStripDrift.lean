import Rule30.CouplerStripeSelectBankVoteEastStripDark

/-! Either the period continues over an entire interval
or a permanent high appears in it or just past it. -/
namespace Rule30.WriteChain.Select.Bank.Vote.East.Strip
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

open Carrier (ray Agree)
attribute [local irreducible] Carrier.ray

variable {x : Row} {m t p : Nat}

theorem drift (h : Loop x ↑m t p) (b : 0<p) (a : Flow.Edge x 0) (n : Nat) :
    Loop x ↑(m+n:Nat) (t+n*p) p ∨
      ∃j : Nat,m≤j ∧ j≤m+n+1 ∧ Light x j (t+n*p+(m+n)+1) := by
  induction n with
  | zero => exact Or.inl (by simpa using h)
  | succ n ih =>
    rw [Nat.succ_mul]
    rcases ih with g|⟨j,l,v,w⟩
    · rcases extend g b a with f|z
      · left
        rw [show m+(n+1)=m+n+1 by omega,Int.natCast_add,Int.natCast_one,←Nat.add_assoc]
        exact f
      right
      refine ⟨m+n+2,by omega,by omega,?_⟩
      rw [Int.natCast_add (m+n)]
      exact fun u g => z u (by omega)
    exact Or.inr ⟨j,l,by omega,fun u g => w u (by omega)⟩

end Rule30.WriteChain.Select.Bank.Vote.East.Strip
