import Rule30.CouplerStripeSelectExchange

/-! Three bits behind the next address operate on the new Q record one tick after that record is written. -/
namespace Rule30.WriteChain.Select.Trail
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

open Switch.Register (right advance start)

def Tail (x : Row) (i : Int) (b p : Bool) :=
  x (i+7)=(b && !p) ∧ x (i+8)=(!p) ∧ x (i+9)=b

theorem hold {x : Row} {t : Nat} {i : Int} {b p q : Bool}
    (h : Tail (right x t) i b p) (e : right x t (i+6)=q) :
    right x (t+1) (i+6)=(q ^^ !p) := by
  rw [advance,show i+6+1=i+7 by omega,show i+6+2=i+8 by omega,e,h.1,h.2.1]
  cases b <;> cases p <;> rfl

end Rule30.WriteChain.Select.Trail
