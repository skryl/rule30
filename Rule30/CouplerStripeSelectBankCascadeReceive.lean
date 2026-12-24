import Rule30.CouplerStripeSelectBankCascadePath

/-! At every settled stage the delivered bit and the
receiver's own bit are operands of the update. The first subsequent
01 emits another command, even when no delay was specified in advance. -/
namespace Rule30.WriteChain.Select.Bank.Cascade
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

open Carrier (ray)

attribute [local irreducible] Carrier.ray first leave index

def prior (x : Row) (s t n : Nat) :=
  ray x (arrive x s t n) (index x s (n+1))

def branch (x : Row) (s t n : Nat) :=
  Relay.mode x (index x s (n+1)) (arrive x s t n)

variable {x : Row} {s t n : Nat}

theorem writes (h : Loaded x s) (l : wake x s (n+1)≤arrive x s t n) :
    Relay.Write x (port x s n) (index x s (n+1)) (leave x s t n+2) (flight x s n)
      (command x s t n) (prior x s t n) (bias x s t n) (branch x s t n) := by
  exact Relay.write (engine h _) l ⟨atPort h _ _,rfl,reaches h _ _⟩ rfl

theorem clean (h : Loaded x s) (l : wake x s (n+1)≤arrive x s t n) :
    Relay.Emits x (index x s (n+1)) (arrive x s t n) (leave x s t (n+1))
      (command x s t (n+1)) := by
  have a := after h t n
  refine ⟨a.1,emitsAt h _ _,?_⟩
  intro u e b f
  exact Nat.not_lt_of_ge (a.2.2 _ e ((actual (engine h _) (by omega)).mpr f)) b

theorem promptly (h : Loaded x s) (l : wake x s (n+1)≤arrive x s t n) :
    leave x s t (n+1)≤arrive x s t n+interval (n+1)+1 := by
  have g := engine h (n+1)
  have e : interval (n+1)%2=0 := by rw [double];omega
  obtain ⟨v,a,b,c⟩ := found g l e
  exact Nat.le_trans ((after h t n).2.2 _ a ((actual g (by omega)).mpr c)) (by omega)

theorem received (h : Loaded x s) (l : settledAt x s (n+1)≤t) :
    wake x s (n+1)≤arrive x s t n := by
  have u := late h t n
  unfold settledAt at l
  unfold arrive
  omega

end Rule30.WriteChain.Select.Bank.Cascade
