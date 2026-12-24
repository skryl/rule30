import Rule30.CouplerStripeSelectBankVoteFlowResult

/-! Every two successive handoffs write a Toffoli target.
This target law requires no special pattern beyond the first
opening and the guaranteed end of the second transfer. -/
namespace Rule30.WriteChain.Select.Bank.Vote.Triple
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

open Switch.Register (right)
attribute [local irreducible] Switch.Register.right

def opening (x : Row) (i : Int) (t n : Nat) :=
  Flow.date x 31 i t n+Flow.pause x 31 i t n

def logic (x : Row) (i : Int) (t : Nat) :=
  right x t (i-2) ^^ (right x t (i-1) && right x t i)

variable {x : Row} {i : Int} {t d u : Nat}

theorem calculate (h : Flow.First x i t d)
    (v : Flow.Transfer x (i-1) (Flow.endAt t d) u) :
    right x (Flow.endAt (Flow.endAt t d) u) (i-2)=logic x i (t+d) := by
  have y := (Flow.low h.openAt).1
  have z := Flow.target x (i-1) (t+d)
  rw [Int.sub_add_cancel] at z
  rw [show i-2=i-1-1 by omega,v.copied,Flow.endAt,z,y,logic,
    show i-2=i-1-1 by omega]
  exact (show ∀c a b : Bool,((c ^^ (a || b)) ^^ (a ^^ b))=(c ^^ (a && b))
    by decide) _ _ _

theorem every (h : Flow.Live x i t) (n : Nat) :
    Flow.output x 31 i t (n+2)=logic x (Flow.site i n) (opening x i t n) := by
  have g := h.issued (n+1)
  rw [Flow.nextDate,Flow.nextSite] at g
  rw [Flow.output,Flow.nextDate x 31 i t (n+1),Flow.nextDate x 31 i t n,
    Flow.nextSite i (n+1),Flow.nextSite i n,
    show Flow.site i n-1-1=Flow.site i n-2 by omega]
  exact calculate (h.issued n).toFirst g

theorem control (h : Flow.Live x i t) (n : Nat) :
    Flow.pause x 31 i t (n+3)=0 ↔
      logic x (Flow.site i n) (opening x i t n)=Flow.phase x 31 i t (n+2) := by
  rw [h.branch (n+2),every h]

theorem feeds (h : Flow.Live x i t) (n : Nat) :
    Flow.output x 31 i t (n+3)=
      (Flow.operand x 31 i t (n+2) ^^ logic x (Flow.site i n) (opening x i t n)) := by
  rw [h.handoff (n+2),every h]

end Rule30.WriteChain.Select.Bank.Vote.Triple
