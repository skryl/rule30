import Rule30.CouplerStripeSelectBankVoteDepthPair

/-! The returned operand moves west on ray three. After
the first two ticks it alternates until and including
the first encounter with the generated marker. -/
namespace Rule30.WriteChain.Select.Bank.Vote.Depth
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

open Carrier (ray)
attribute [local irreducible] Carrier.ray

structure Stored (x : Row) (p : Bool) (t : Nat) : Prop where
  zero : ray x t 2=false
  keep : ray x t 3=bit p t
  early : t=2 → ray x t 4=p ∧ ray x t 5=p
  late : 2<t → (ray x t 3 || ray x t 4)=true

variable {x : Row} {p a : Bool} {k t : Nat}

theorem startOne (h : Pins x p) :
    ray x 1 2=(!p) ∧ ray x 1 3=(!p) ∧ ray x 1 4=true := by
  have e : ray x 0=x := by funext i;simp [ray,Rule30.run]
  rw [step2 x 0,step3 x 0,step4 x 0,e,h.zero,h.one,h.two,h.three,h.four]
  cases p <;> decide

theorem startTwo (h : Pins x p) (g : Gap x k a) : Stored x p 2 := by
  have v := g.size
  obtain ⟨z,c⟩ := front h g (t:=1) (by omega)
  obtain ⟨u,d,e⟩ := startOne h
  have s := c (by decide)
  refine ⟨?_,?_,?_,by omega⟩
  · rw [step2 x 1,z,s,u]
    simp [Rule30.localRule]
  · rw [step3 x 1,s,u,d]
    cases p <;> decide
  intro _
  rw [step4 x 1,step5 x 1,u,d,e]
  simp [Rule30.localRule]

theorem extend (h : Pins x p) (g : Gap x k a) (l : 2≤t) (u : t<k)
    (v : Stored x p t) : Stored x p (t+1) := by
  obtain ⟨e,y⟩ := front h g u
  have z := y (by omega)
  refine ⟨?_,?_,by omega,?_⟩
  · rw [step2,e,z,v.zero]
    rfl
  · rw [step3,z,v.zero,v.keep,nextBit]
    simp [Rule30.localRule]
  intro _
  rw [step3,step4,z,v.zero]
  cases ray x t 3 <;> simp [Rule30.localRule]

theorem keep (h : Pins x p) (g : Gap x k a) (l : 2≤t) (u : t≤k) : Stored x p t := by
  induction t with
  | zero => omega
  | succ t ih =>
    by_cases e : t+1=2
    · rw [e]; exact startTwo h g
    exact extend h g (by omega) (by omega) (ih (by omega) (by omega))

end Rule30.WriteChain.Select.Bank.Vote.Depth
