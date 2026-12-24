import Rule30.CouplerStripeSelectBankVoteForkChoice
import Rule30.CouplerStripeSelectBankVoteForkScale

/-! Two fixed patches differ only at site −7. The value
physically overwritten there is the next selector. Their common
launches distinguish a fixed nearby slot from unboundedly many
recurring far slots. The extra far input is optional. -/
namespace Rule30.WriteChain.Select.Bank.Vote.Fork
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

open Switch.Register (right)
attribute [local irreducible] Switch.Register.right Carrier.ray

structure Decision (k n : Nat) (a : Bool) : Prop where
  deeper : 5≤k
  source : ∀c v,Path (row k c v) n c
  near : ∀v,Flow.Link (row k true v) (ask n) 4 true true
  far : ∀v,Flow.Link (row k false v) (ask n) k true a
  nearAnswer : answer (row k true true) (ask n) 4 true=answer (row k true false) (ask n) 4 true
  farAnswer : answer (row k false true) (ask n) k a=(!answer (row k false false) (ask n) k a)
  nearWait : nextWait (row k true true) (ask n) 4 true=nextWait (row k true false) (ask n) 4 true
  farWait : nextWait (row k false true) (ask n) k a=0 ↔ nextWait (row k false false) (ask n) k a≠0

theorem decideAt {k n : Nat} {a : Bool} (l : 5≤k)
    (f : ∀v,Flow.Link (row k false v) (ask n) k true a) : Decision k n a :=
  ⟨l,fun c v => path l c v n,fun v => command l v n,f,nearUnchanged l true n,
    farReply _ _ _ f,nearSame l _,farDiff _ _ _⟩

theorem unbounded (r : Nat) :
    ∃m k a b,r<k ∧ 5≤k ∧
      (∀v,Flow.Returns (row k false v) true (m+1) k a b) ∧
      ∀n : Nat,Decision k (index m n) a := by
  obtain ⟨m,k,a,u,l,z,g⟩ := large r
  have f (v : Bool) : Flow.Returns (row k false v) true (m+1) k a (Depth.label true (m+1) k) := by
    rw [left]
    have d : Flow.Patch (Depth.load true k v) (Depth.base true) (Depth.slot k) 1 := by
      intro i h
      rw [Depth.load,if_neg (by unfold Flow.site at h;omega)]
    exact Flow.returns (Depth.repeatAt z g (Or.inl l) (Depth.preserved true k v)) d
  refine ⟨m,k,a,_,u,l,f,?_⟩
  intro n
  apply decideAt l
  intro v
  rw [day]
  exact (f v).2 n

theorem twoRows (r : Nat) :
    ∃m k a,r<k ∧ 5≤k ∧ ∀n : Nat,
      let s := ask (index m n)
      let y := Triple.seed true false true
      Flow.Link (Depth.base true) s k true a ∧ Flow.Link y s 4 true true ∧
      right (Depth.base true) (turn (index m n)+7) (-7)=false ∧
      right y (turn (index m n)+7) (-7)=true := by
  obtain ⟨m,k,a,_,u,l,_,d⟩ := unbounded r
  refine ⟨m,k,a,u,l,?_⟩
  intro n
  have e := d n
  have f := e.far false
  have g := e.near false
  have b := (e.source false false).history.written
  have c := (e.source true false).history.written
  rw [original] at f b
  rw [fixed l] at g c
  exact ⟨f,g,b,c⟩

end Rule30.WriteChain.Select.Bank.Vote.Fork
