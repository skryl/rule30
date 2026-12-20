import Rule30.BobbinRelayBankDemo
import Rule30.BobbinRelayBankFourResponse

/-!
A separate 21-site demonstration. Three operands enter once at time zero.
In the right-moving frame the same ray reports c, NAND(a,b), c, and the
entire nonnegative half returns. The outputs repeat every 256 ticks.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Bank.Four.BusDemo
open Pulse Packet Demo
set_option Elab.async false

def seed (c a b : Bool) : Nat := 0xa600 + 2^7*c.toNat + 2^20*a.toNat + 2^17*b.toNat

theorem literals (c a b : Bool) (j : Fin 21) :
    (seed c a b).testBit j.val =
      (if j.val=7 then c else if j.val=20 then a else if j.val=17 then b
        else (0xa600:Nat).testBit j.val) := by
  decide +revert +kernel

theorem add (z t u : Nat) : evolve z (t+u)=evolve (evolve z t) u := by
  induction t generalizing z with
  | zero => simp [evolve]
  | succ t ih => rw [Nat.succ_add,evolve,ih,evolve]

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
theorem returnAll (c a b : Bool) (k : Nat) :
    evolve (seed c a b) (k*256)=seed c a b := by
  have e (c a b : Bool) : evolve (seed c a b) 256=seed c a b := by
    decide +revert +kernel
  induction k with
  | zero => simp [evolve]
  | succ k ih => rw [Nat.succ_mul,add,ih,e]

theorem cycles (c a b : Bool) (k t j : Nat) :
    cell (row (seed c a b)) (k*256+t) j =
      (evolve (seed c a b) t).testBit j := by
  rw [cell,Int.add_comm,atCell,add,returnAll]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
theorem gates (c a b : Bool) (k : Nat) :
    let x := row (seed c a b)
    let t := k*256+252
    let y := !(a && b)
    cell x (k*256+2) 4=c ∧
    cell x t 4=y ∧ cell x t 3=(c && !y) ∧ cell x t 2=(!(c || y)) ∧
    cell x t 1=(c ^^ y) ∧ cell x t 0=(c && y) ∧ cell x (k*256+255) 4=c := by
  have test (c a b : Bool) :
      let s := seed c a b
      let z := evolve s 252
      let y := !(a && b)
      (evolve s 2).testBit 4=c ∧
      z.testBit 4=y ∧ z.testBit 3=(c && !y) ∧ z.testBit 2=(!(c || y)) ∧
      z.testBit 1=(c ^^ y) ∧ z.testBit 0=(c && y) ∧
      (evolve s 255).testBit 4=c := by
    decide +revert +kernel
  simpa only [← cycles c a b k] using test c a b

end Rule30.ForwardLoom.Bobbin.Relay.Bank.Four.BusDemo
