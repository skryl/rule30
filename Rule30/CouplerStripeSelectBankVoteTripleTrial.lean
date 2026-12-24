import Rule30.CouplerStripeSelectBankVoteTriplePair
import Rule30.CouplerStripeSelectBankVoteTriplePlan

/-! At any selected transfer of any chain all eight triples
can occur on finite initial rows. The earlier dates and the
strict eastern context agree through the chosen opening. -/
namespace Rule30.WriteChain.Select.Bank.Vote.Triple
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

open Switch.Register (right Shared)
attribute [local irreducible] Switch.Register.right Carrier.ray

def Trial (x y : Row) (i : Int) (t n : Nat) (c a b : Bool) :=
  let j := Flow.site i n
  let v := opening x i t n
  opening y i t n=v ∧ Shared (j+1) y x ∧
  right y v (j-2)=c ∧ right y v (j-1)=a ∧ right y v j=b

theorem trial (x : Row) (i : Int) (t n : Nat) (c a b : Bool) :
    ∃y,Flow.Patch y x i (n+3) ∧ Trial x y i t n c a b := by
  let j := Flow.site i n
  let v := opening x i t n
  obtain ⟨z,f,g,h⟩ := Flow.setTwo x j v a b
  obtain ⟨y,u,w⟩ := Flow.setOne z (j-2) v c
  have s : Shared (j-1) y z := fun r e => u r (by omega)
  have e : Shared (Flow.site i n+1) y x := fun r l =>
    (s r (by unfold j;omega)).trans (Flow.outside f r l)
  refine ⟨y,?_,?_,e,w,(s.after v _ (Int.le_refl _)).trans g,(s.after v j (by omega)).trans h⟩
  · intro r l
    unfold Flow.site at l
    rw [u _ (by unfold j Flow.site;omega)]
    exact f _ (by unfold j Flow.site;omega)
  rw [opening,opening,Flow.equalDate e _ _ _ (by omega),Flow.equalPause e _ _ _ (Int.le_refl _)]

variable {x y : Row} {i : Int} {t n : Nat} {c a b : Bool}

theorem raw (h : Flow.Live y i t) (g : Trial x y i t n c a b) :
    Flow.output y 31 i t (n+2)=target c a b ∧
    (Flow.pause y 31 i t (n+3)=0 ↔ target c a b=Flow.phase y 31 i t (n+2)) := by
  obtain ⟨u,_,r,s,w⟩ := g
  have v := every h n
  rw [logic,u,r,s,w] at v
  rw [h.branch (n+2),v]
  exact ⟨rfl,Iff.rfl⟩

end Rule30.WriteChain.Select.Bank.Vote.Triple
