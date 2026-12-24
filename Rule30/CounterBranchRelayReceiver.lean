import Rule30.CounterBranchRelayContact
import Rule30.CounterBranchRelaySequence
import Rule30.CounterBranchRelayDecisions
import Rule30.CounterBranchRelayImpact

/-! If all cells beyond the last candidate address are arbitrary, the common multiplexer and its NOR receiver resynchronize within seven periods. No diagnostic changes are used in the original orbit. -/
namespace Rule30.CounterBranch.Relay
open Carrier (Agree ray)
open Transit.Wake
open WriteChain.Bank.ForkCheck (pulse mask)
set_option Elab.async false
set_option maxRecDepth 4300
set_option maxHeartbeats 950000

variable {q r s : Bool} {y : Row}

theorem Contact.repair (h : Contact q r s)
    (a : Agree 22501 (ray (input q r s) time) y) (n : Nat) (l : n≤7) :
    Agree (22501+↑n) (ray (input q r s) time) (ray y (24*n)) := by
  induction n with
  | zero => simpa only [Nat.mul_zero,start,Int.natCast_zero,Int.add_zero] using a
  | succ n ih =>
    obtain ⟨t,b,g⟩ := h.pass (22501+n) (by omega) (by omega)
    rw [Carrier.add] at g
    have c := (sync (ih (by omega)) g).after (24-(t+1))
    rw [←Carrier.add,←Carrier.add _ (t+1),Nat.add_sub_of_le (by omega : t+1≤24),
      ←Carrier.add y,←Nat.mul_succ,show (22501:Int)+n+1=22501+↑(n+1:Nat) by omega] at c
    intro i e
    exact (h.period i (by omega)).symm.trans (c i e)

theorem Contact.recover (h : Contact q r s) (m : Nat)
    (a : Agree 22501 (ray (input q r s) (time+24*m)) y) :
    ∀u : Nat,Agree 22508 (ray (input q r s) (time+u)) (ray y (168+u)) := by
  have b : Agree 22501 (ray (input q r s) time) y := by
    rw [Carrier.add] at a
    exact fun i l => ((h.period.multiple m) i (by omega)).symm.trans (a i l)
  have g : Agree 22508 (ray (input q r s) time) (ray y 168) := h.repair b 7 (by decide)
  intro u
  rw [Carrier.add,Carrier.add y]
  exact g.after u

theorem reusable (q r s : Bool) (m : Nat)
    (a : Agree 22501 (ray (input q r s) (time+24*m)) y) (n : Nat) :
    let t := 168+24*n
    ray y t 22506=mux q r s ∧ ray y t 22507=old q r s ∧
    ray y (t+1) 22507=nor (mux q r s) (old q r s) ∧
    ray y (t+3) 22501=mux q r s := by
  have h := receiver q r s
  have f := h.recover m a
  obtain ⟨p,g,w,k⟩ := h.action n
  rw [p,g] at w
  dsimp only
  rw [Nat.add_assoc 168 _ 1,Nat.add_assoc 168 _ 3,
    ←f _ 22506 (by decide),←f _ 22507 (by decide),
    ←f (24*n+1) 22507 (by decide),←f (24*n+3) 22501 (by decide),
    ←Nat.add_assoc time _ 1,←Nat.add_assoc time _ 3]
  exact ⟨p,g,w,k⟩

end Rule30.CounterBranch.Relay
