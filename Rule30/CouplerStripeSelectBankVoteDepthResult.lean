import Rule30.CouplerStripeSelectBankVoteDepthPulse

/-! For each of the two fixed rows and every bound, a greater
address is revisited without limit. Its aligned value is fed back
with constant polarity. The high seed actually inverts the selected
cell at every one of these visits. -/
namespace Rule30.WriteChain.Select.Bank.Vote.Depth
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

open Carrier (ray)
open Switch.Register (right Shared)
attribute [local irreducible] Switch.Register.right Carrier.ray

theorem physical (x : Row) (s t : Nat) (j : Int) :
    ray (right x s) t j=Rule30.run x (s+t) (↑s+j-↑t) := by
  have e := Switch.Register.west (right x s) t (j-2*↑t)
  rw [show j-2*↑t+2*↑t=j by omega,←Switch.Register.add] at e
  rw [←e]
  unfold right
  rw [show j-2*↑t+↑(s+t:Nat)=↑s+j-↑t by omega]

theorem location (x : Row) (s k : Nat) (a : Bool) :
    data (done (right x s) k a) k=
      Rule30.run x (s+finish k a) (↑(s+finish k a:Nat)-2*↑k-1) := by
  rw [done,←Switch.Register.add,data,slot]
  unfold right
  congr 1
  omega

theorem writes (p : Bool) (r : Nat) :
    ∃m k a b,r<k ∧ Repeated (base p) p m k a b ∧
      ∀x : Row,Shared (slot k+1) x (base p) → Repeated x p m k a b := by
  obtain ⟨k,a,u,l,g⟩ := large p (r+2)
  have c : Clear p k := Or.inl (by omega)
  exact ⟨_,k,a,_,by omega,repeatAt l g c (fun _ _ => rfl),fun _ s => repeatAt l g c s⟩

theorem toggles (r : Nat) :
    ∃m k a b,r<k ∧ Repeated (base true) true m k a b ∧
      ∀n : Nat,data (done (atVisit (base true) m n) k a) k=
        (!data (atVisit (base true) m n) k) := by
  obtain ⟨m,k,a,b,u,h,_⟩ := writes true r
  refine ⟨m,k,a,b,u,h,?_⟩
  intro n
  rw [h.written,Bool.xor_true]

theorem both (p : Bool) (r : Nat) :
    ∃m k a b,r<k ∧ ∀v : Bool,Repeated (load p k v) p m k a b ∧
      ∀n : Nat,data (done (atVisit (load p k v) m n) k a) k=
        (data (done (atVisit (base p) m n) k a) k ^^ v) := by
  obtain ⟨m,k,a,b,u,h,g⟩ := writes p r
  refine ⟨m,k,a,b,u,?_⟩
  intro v
  refine ⟨g _ (preserved p k v),?_⟩
  intro n
  rw [done,done,atVisit,atVisit,←Switch.Register.add,←Switch.Register.add,line]

end Rule30.WriteChain.Select.Bank.Vote.Depth
