import Rule30.CouplerStripeSelectBankVotePivotProgram
import Rule30.CouplerStripeSelectBankVotePivotScale

/-! On one finite seed alone the same rewritten bit
alternates between a nearby selection and strictly greater depths.
There is no upper bound on these recurring greater depths.
An optional far input affects the far operation only. -/
namespace Rule30.WriteChain.Select.Bank.Vote.Pivot
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

open Switch.Register (right Shared)
attribute [local irreducible] Switch.Register.right Carrier.ray

def nearby (n : Nat) := ask (2*n)
def farther (n : Nat) := ask (2*n+1)

structure Choice (k n : Nat) (a : Bool) : Prop where
  deeper : 8≤k
  cycles : ∀v,Pair (Depth.load true k v) n
  far : ∀v,Flow.Link (Depth.load true k v) (farther n) k true a
  same : Fork.answer (Depth.load true k true) (nearby n) 7 true=
    Fork.answer (Depth.base true) (nearby n) 7 true
  opposite : Fork.answer (Depth.load true k true) (farther n) k a=
    (!Fork.answer (Depth.base true) (farther n) k a)
  sameWait : Fork.nextWait (Depth.load true k true) (nearby n) 7 true=
    Fork.nextWait (Depth.base true) (nearby n) 7 true
  oppositeWait : Fork.nextWait (Depth.load true k true) (farther n) k a=0 ↔
    Fork.nextWait (Depth.base true) (farther n) k a≠0

theorem choose {k n : Nat} {a : Bool} (h : 8≤k)
    (g : ∀v,Flow.Link (Depth.load true k v) (farther n) k true a) : Choice k n a := by
  have e := Depth.preserved true k true
  have y := g false
  rw [Depth.plain] at y
  refine ⟨h,fun v => alternate (loaded h v) n,g,?_,?_,?_,?_⟩
  · exact Flow.equalOutput e _ _ _ (by unfold Depth.slot Flow.site;omega)
  · rw [Fork.answer,Fork.answer,(g true).reply,y.reply,Depth.line]
    simp
  · exact Flow.equalPause e _ _ _ (by unfold Depth.slot Flow.site;omega)
  have u := Fork.farDiff k (farther n) a
  rw [Fork.original,Fork.left] at u
  exact u

theorem unbounded (r : Nat) :
    ∃m k a b,r<k ∧ 8≤k ∧
      (∀v,Flow.Returns (Depth.load true k v) true (m+4) k a b) ∧
      ∀n : Nat,Choice k (index m n) a := by
  obtain ⟨m,k,a,u,h,l,g⟩ := large r
  have z := returns h l g
  refine ⟨m,k,a,_,u,h,z,?_⟩
  intro n
  apply choose h
  intro v
  rw [farther,day]
  exact (z v).2 n

theorem single :
    (∀j,Pair (Depth.base true) j) ∧
    ∀r : Nat,∃m k a,r<k ∧ 8≤k ∧ ∀n : Nat,
      Flow.Link (Depth.base true) (nearby (index m n)) 7 true true ∧
      Flow.Link (Depth.base true) (farther (index m n)) k true a := by
  refine ⟨alternate original,?_⟩
  intro r
  obtain ⟨m,k,a,_,u,h,_,f⟩ := unbounded r
  refine ⟨m,k,a,u,h,?_⟩
  intro n
  have y := (f n).far false
  rw [Depth.plain] at y
  exact ⟨(alternate original _).near,y⟩

end Rule30.WriteChain.Select.Bank.Vote.Pivot
