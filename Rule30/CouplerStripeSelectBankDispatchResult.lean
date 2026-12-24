import Rule30.CouplerStripeSelectBankDispatchMachine
import Rule30.CouplerStripeSelectBankDispatchParity
import Rule30.CouplerStripeSelectBankDispatchPin

/-! Every lower command can change the next top emission,
with every other command on the first path fixed. The same two
preparations witness the change for both settings of the input pin. -/
namespace Rule30.WriteChain.Select.Bank.Dispatch
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

open Gate (Op)
open Rule30.WriteChain.Bank.Degree (Word sameExcept)
open Strip.Head.Train.Compare.Order.Bridge.Bank.Relay (slot)

attribute [local irreducible] Carrier.ray Cascade.leave Cascade.index adjustment update build atLoad

def final (xs : List Op) (n : Nat) (v : Word) (z : Bool) (k : Nat) :=
  Cascade.command (build xs n v z) (atLoad xs n) (start xs n 0+4*k) n

theorem top (xs : List Op) (n : Nat) (v : Word) (z : Bool) (b : 2≤n) :
    final xs n v z 0=Gate.follow xs z ∧
      final xs n v z 1=(Gate.follow xs z ^^ update n v) := by
  have a := ((execute xs n v z b 0).2 n (Nat.le_refl n)).1
  have e := ((execute xs n v z b 1).2 n (Nat.le_refl n)).1
  have d : output xs n v z n=Gate.follow xs z := by rw [output,slot,if_neg (Nat.lt_irrefl n)]
  have u : update n (output xs n v z)=update n v := fixed (fun j l => if_pos l)
  refine ⟨a.trans d,e.trans ?_⟩
  change (output xs n v z n ^^ update n (output xs n v z))=_
  rw [d,u]

theorem independent (xs : List Op) (n i : Nat) (b : 2≤n) (l : i<n) :
    ∃v w : Word,sameExcept n i v w ∧ v i≠w i ∧ ∀z : Bool,
      final xs n v z 0=final xs n w z 0 ∧ final xs n v z 1≠final xs n w z 1 := by
  obtain ⟨v,w,a,c,d⟩ := uses n i l
  refine ⟨v,w,a,c,fun z => ?_⟩
  obtain ⟨p,q⟩ := top xs n v z b
  obtain ⟨r,s⟩ := top xs n w z b
  exact ⟨p.trans r.symm,fun h => d (Bool.xor_right_inj.mp (q.symm.trans (h.trans s)))⟩

theorem four (xs : List Op) (n i : Nat) (b : 2≤n) (l : i<n)
    (h : Gate.follow xs false≠Gate.follow xs true) :
    ∃v w : Word,sameExcept n i v w ∧ v i≠w i ∧
      ∀r d : Bool,∃u z,(u=v ∨ u=w) ∧ final xs n u z 0=r ∧ final xs n u z 1=d := by
  obtain ⟨v,w,a,c,e⟩ := independent xs n i b l
  refine ⟨v,w,a,c,fun r d => ?_⟩
  obtain ⟨z,y⟩ : ∃z,Gate.follow xs z=r := by
    by_cases p : Gate.follow xs false=r
    · exact ⟨false,p⟩
    exact ⟨true,(show ∀a b c : Bool,a≠b → a≠c → b=c by decide) _ _ _ h p⟩
  by_cases p : final xs n v z 1=d
  · exact ⟨v,z,Or.inl rfl,(top xs _ _ _ b).1.trans y,p⟩
  exact ⟨w,z,Or.inr rfl,(top xs _ _ _ b).1.trans y,
    (show ∀a b c : Bool,a≠b → a≠c → b=c by decide) _ _ _ (e z).2 p⟩

end Rule30.WriteChain.Select.Bank.Dispatch
