import Rule30.CouplerStripeSelectBankVoteEastRulerProgramLoad

/-! At every even tick the rightmost two cells are
01. The left neighbor is complemented and the transfer into its
own left neighbor is immediate. The same chain then continues
through the program, the scan fixture and the growing region. -/
namespace Rule30.WriteChain.Select.Bank.Vote.East.Ruler.Program
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

open Carrier (ray Agree)
attribute [local irreducible] Carrier.ray
open Switch.Register (right Shared Cycle)
attribute [local irreducible] Switch.Register.right
open Bridge (Point place)
attribute [local irreducible] Strip.cutoff Strip.lag Strip.required
open Bridge (Before)

def date (x : Row) (n t k : Nat) := Flow.date x (high n) (start n) t k
def answer (x : Row) (n t k : Nat) := Flow.output x (high n) (start n) t k
def control (x : Row) (n t k : Nat) :=
  decide (Flow.pause x (high n) (start n) t (k+1)=0)

variable {x : Row} {n t : Nat}

theorem Layout.chain (a : Layout x n) (t : Nat) : Chain x (high n) (start n) t :=
  proceeds (beacon a.seed) (room n) (edge a.seed) t

theorem Layout.pin (a : Layout x n) (t : Nat) :
    right x t (start n+1)=false ↔ t%2=0 := by
  induction t with
  | zero => rw [Switch.Register.start,a.guard];decide
  | succ t ih =>
    rw [Switch.Register.advance,show start n+1+1=↑(high n) by unfold start high;omega,
      beacon a.seed t,Bool.true_or,Bool.xor_true]
    cases c : right x t (start n+1) <;> simp [c] at ih ⊢ <;> omega

theorem Layout.begin (a : Layout x n) (t : Nat) :
    Flow.pause x (high n) (start n) t 0=0 ↔ t%2=0 := by
  rw [Flow.immediate ((a.chain t).issued 0).toFirst,Flow.site,Flow.date,Int.natCast_zero,
    Int.sub_zero,a.pin]

structure Launch (x : Row) (n t : Nat) : Prop where
  pin : right x t (start n+1)=false ∧ right x t (start n+2)=true
  starts : date x n t 1=t+1
  reset : right x (t+1) (start n)=(!right x t (start n))
  handoff : answer x n t 1=(right x t (start n-1) ^^ right x t (start n))
  chain : Chain x (high n) (start n) t

theorem Layout.launch (a : Layout x n) (b : t%2=0) : Launch x n t := by
  have e : right x t (start n+2)=true := by
    rw [show start n+2=↑(high n) by unfold start high;omega,beacon a.seed]
  refine ⟨⟨(a.pin t).mpr b,e⟩,?_,?_,?_,a.chain t⟩
  · rw [date,Flow.nextDate,Flow.endAt,(a.begin t).mpr b,Flow.date,Nat.add_zero]
  · rw [Switch.Register.advance,e,Bool.or_true,Bool.xor_true]
  rw [answer,(a.chain t).handoff 0,Flow.operand,Flow.output,Flow.date,Flow.site,
    Int.natCast_zero,Int.sub_zero]

end Rule30.WriteChain.Select.Bank.Vote.East.Ruler.Program
