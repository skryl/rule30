import Rule30.CouplerStripeSelectBankVoteForkInput

/-! The four visits at each turn. The first short gate
precedes an actual flip of the selector. The second short gate
carries the answer on to the selection point. -/
namespace Rule30.WriteChain.Select.Bank.Vote.Fork
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

open Switch.Register (right)
attribute [local irreducible] Switch.Register.right Carrier.ray

def first (n : Nat) := 16384*n+4096
def turn (n : Nat) := 16384*n+8192
def relay (n : Nat) := 16384*n+12288
def ask (n : Nat) := 16384*n+16384

variable {x : Row} {c : Bool} (h : Ready x c)
include h

theorem init (n : Nat) : Triple.Packed (right x (first n)) (Triple.call c false true) := by
  have y := Triple.repeatAt h (2*n)
  rw [show Triple.date (2*n)=first n by unfold first Triple.date;omega,
    Depth.bit,Depth.bit,Depth.odd,decide_eq_false (by omega)] at y
  exact y

theorem atTurn (n : Nat) : Triple.Packed (right x (turn n)) (Triple.slate c true false) := by
  rw [show turn n=first n+4096 by unfold turn first;omega]
  have e := Triple.delivered (a:=false) (b:=true) (init h n)
  simpa only [Bool.not_false,Bool.not_true] using e

theorem pass (n : Nat) : Triple.Packed (right x (relay n)) (Triple.call c true false) := by
  rw [show relay n=turn n+4096 by unfold relay turn;omega,Switch.Register.add]
  exact Triple.enter (atTurn h n)

theorem atAsk (n : Nat) : Triple.Packed (right x (ask n)) (Triple.slate c false true) := by
  rw [show ask n=relay n+4096 by unfold ask relay;omega]
  have e := Triple.delivered (a:=true) (b:=false) (pass h n)
  simpa only [Bool.not_false,Bool.not_true] using e

theorem cells (n : Nat) :
    right x (ask n) (-7)=c ∧ ∀i : Int,-6≤i → i<0 → right x (ask n) i=false := by
  have z := atAsk h n
  obtain ⟨m,u,w⟩ := Triple.read z
  refine ⟨?_,?_⟩
  · simpa using m
  intro i l e
  by_cases v : -4≤i
  · exact Triple.clear z i v e
  obtain rfl|rfl : i= -6 ∨ i= -5 := by omega
  · exact u
  exact w

end Rule30.WriteChain.Select.Bank.Vote.Fork
