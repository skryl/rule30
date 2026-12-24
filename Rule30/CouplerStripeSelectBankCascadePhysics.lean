import Rule30.CouplerStripeSelectBankCascadeLogic
import Rule30.CouplerStripeSelectBankCascadeAlign

/-! Anti-periodicity holds at the variable arrivals as well
as at the following emissions. An extra receiver half-period leaves
the arriving pulse and receiver mode fixed and flips the old bit. -/
namespace Rule30.WriteChain.Select.Bank.Cascade
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

open Carrier (ray)
attribute [local irreducible] Carrier.ray first leave index

def outgoing (x : Row) (s n : Nat) := fun t => command x s t n

def atArrival (x : Row) (s n : Nat) := fun t => prior x s t n

variable {x : Row} {s t n : Nat}

theorem issuedFlip (h : Loaded x s) (n : Nat) :
    Flips x s n (outgoing x s n) := fun _ => opposite h

theorem arriveShift (h : Loaded x s) (l : settledAt x s n≤t) :
    arrive x s (t+interval n) n=arrive x s t n+interval n := by
  rw [arrive,arrive,shift h l]
  omega

theorem arriveCycle (h : Loaded x s) (l : settledAt x s (n+1)≤t) :
    arrive x s (t+interval (n+1)) n=arrive x s t n+interval (n+1) := by
  have z := enough h l (Nat.le_succ n)
  rw [double,←Nat.add_assoc,arriveShift h (by omega),arriveShift h z,Nat.add_assoc]

theorem priorFlip (h : Loaded x s) (n : Nat) :
    Flips x s (n+1) (atArrival x s n) := by
  intro t l
  unfold atArrival prior
  rw [arriveCycle h l,(engine h _).flips _ (received h l)]

theorem receiver (h : Loaded x s) (l : settledAt x s (n+1)≤t) :
    command x s (t+interval (n+1)) n=command x s t n ∧
      branch x s (t+interval (n+1)) n=branch x s t n ∧
      bias x s (t+interval (n+1)) n=bias x s t n := by
  have z := enough h l (Nat.le_succ n)
  have d : command x s (t+interval (n+1)) n=command x s t n := by
    rw [double,←Nat.add_assoc,opposite h (by omega),opposite h z,Bool.not_not]
  have a := arriveCycle h l
  have b : settledAt x s (n+1)≤arrive x s t n := by
    have k := late h t n
    unfold arrive
    omega
  refine ⟨d,?_,?_⟩
  · rw [branch,branch,a,Relay.align (engine h _) b (track h _)]
  have e := reaches h (t+interval (n+1)) n
  have f : Relay.feed x (arrive x s t n+interval (n+1)) (index x s (n+1))=
      Relay.feed x (arrive x s t n) (index x s (n+1)) :=
    (track h _ _ (received h l)).1 _ (by omega)
  rw [a,f,reaches h,d] at e
  exact (Bool.xor_right_inj.mp e).symm

theorem monotone (h : Loaded x s) (t n : Nat) :
    arrive x s t n≤arrive x s (t+4) n := by
  have y := advance h (Nat.le_add_right t 4) n
  unfold arrive
  omega

end Rule30.WriteChain.Select.Bank.Cascade
