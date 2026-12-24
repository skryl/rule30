import Rule30.CouplerStripeBankDegreeResult

/-! A guarded register can compare a query bit with the live clock pulse. The resulting trajectory agrees with the register carrying the answer from the second tick onward. -/
namespace Rule30.WriteChain.Bank.Query
open Carrier (ray Agree)
open Strip.Head.Train.Compare.Order.Bridge.Bank
open Strip.Head.Train.Compare.Order.Bridge.Bank.Relay (record)
set_option Elab.async false
set_option maxRecDepth 4200
set_option maxHeartbeats 1000000

/-- The two literal operands are ORed and retained just on a hit. -/
def answer (p a h b : Bool) := (a == p) && (h || b)

/-- A reference triple is p,0,r. When the actual guard is high
the next update ignores the old actual value and restores the reference. -/
def Valid (p r a h b : Bool) :=
  (a=p ∧ h=false ∧ b=r) ∨ (h=true ∧ (p ^^ a)=(!r))

def tick (p a h : Bool) := p ^^ (a || h)

theorem beginStep (l p a h b : Bool) :
    Valid (l ^^ p) (p ^^ answer p a h b)
      (tick l p a) (tick p a h) (tick a h b) := by
  unfold Valid
  decide +revert +kernel

theorem nextStep (l p r a h b : Bool) (v : Valid p r a h b) :
    Valid (l ^^ p) (p ^^ r) (tick l p a) (tick p a h) (tick a h b) ∧
    tick a h b=(p ^^ r) ∧
    (p=true → tick p a h=false) ∧ (h=false → tick p a h=false) := by
  unfold Valid at *
  decide +revert +kernel

theorem adjacent {y : Row} {t : Nat} {j : Int}
    (h : ray y t (j-1)=false) (g : ray y (t+1) (j-1)=false) :
    ray y t (j-3)=ray y t (j-2) := by
  rw [Carrier.advance,show j-1-2=j-3 by omega,show j-1-1=j-2 by omega,
    localRule,h,Bool.or_false] at g
  exact (show ∀a b : Bool,(a ^^ b)=false → a=b by decide) _ _ g

theorem reference {y : Row} {t : Nat} {j : Int}
    (h : ray y t (j-1)=false) (g : ray y (t+1) (j-1)=false) :
    ray y (t+1) (j-2)=(ray y t (j-4) ^^ ray y t (j-2)) ∧
    ray y (t+1) j=(ray y t (j-2) ^^ ray y t j) := by
  rw [Carrier.advance,Carrier.advance,show j-2-2=j-4 by omega,show j-2-1=j-3 by omega,
    localRule,localRule,adjacent h g,h]
  simp

end Rule30.WriteChain.Bank.Query
