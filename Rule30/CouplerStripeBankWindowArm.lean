import Rule30.CouplerStripeBankWindowCross

/-! At tick zero only 119 sites are prepared. A pair of clock bits is ready immediately. The fixed background ends at site zero and the east is blank. -/
namespace Rule30.WriteChain.Bank.Window
open Duplex (Bits)
open Carrier (Agree ray background)
open Strip.Head.Train.Compare.Order
open Strip.Head.Train.Compare.Order.Bridge.Bank (installed displacement target tap)
set_option Elab.async false
set_option maxRecDepth 4300
set_option maxHeartbeats 950000

open Strip.Head.Train.Compare.Order.Bridge.Bank (get seed span phase)
open Strip.Head.Train.Compare.Order.Bridge.Bank.Relay (slot record empty)

variable {x : Row} {t : Nat} {q r : Bool}

open Strip.Head.Train.Compare.Order.Bridge.Bank.Shield (firstRank secondRank pack packed secondPass)
open Plan.Packed (ones ones_bit)

def date (q : Bool) : Nat := if q then 160 else 164

def code (q : Bool) : Nat :=
  if q then 0x42fd60f56377f6daf2ecc4e022a0a2 else 0x6f6fdf6d7d6e01e15901ff4022a0a2

def arm (q r : Bool) : Row := fun j =>
  if j≤0 then background j else
  if j<118 then (code q).testBit (j-1).toNat else if j=118 then r else decide (j=119)

theorem right (q r : Bool) (j : Int) (l : 119<j) : arm q r j=false := by
  rw [arm,if_neg (by omega),if_neg (by omega),if_neg (by omega),decide_eq_false (by omega)]

theorem digits (q r : Bool) : arm q r 30=q ∧ arm q r 118=r ∧ arm q r 119=true := by
  cases q <;> cases r <;> decide +kernel

theorem literal (q r : Bool) :
    Agree 117 (arm q r) (ray seed (date q)) := by
  have g : pack (date q) &&& ones 117=code q &&& ones 117 := by cases q <;> decide +kernel
  have e : ray background (date q)=background := by
    cases q
    · exact Bridge.Bank.period 41
    exact Bridge.Bank.period 40
  intro j l
  rw [arm]
  by_cases b : j≤0
  · rw [if_pos b,Bridge.Bank.defect.1.after _ _ b,e]
  have u := congrArg (fun v : Nat => v.testBit (j-1).toNat) g
  simp only [Nat.testBit_and,ones_bit,decide_eq_true (by omega : (j-1).toNat<117),
    Bool.and_true] at u
  rw [if_neg b,if_pos (by omega),←u,←packed,show ↑(j-1).toNat+1=j by omega]

theorem idle (q r : Bool) :
    installed (arm q r) 0 1 (record (arm q r) 0) r := by
  have z : 152≤date q := by cases q <;> decide
  have b := literal q r
  have m : Agree (↑(tap 1)-1) (ray (arm q r) 0) (ray seed (date q+8*98)) := by
    rw [secondRank]
    intro j l
    have g := (secondPass.later z).times 98 j (by omega)
    rw [g]
    simpa only [ray,Rule30.run,Int.natCast_zero,Int.sub_zero] using b j (by omega)
  refine ⟨Bridge.Bank.Relay.canonical (x:=arm q r) (k:=1) (t:=0) (a:=date q+8*98) ?_ ?_ m,?_,?_⟩
  · cases q <;> decide
  · have e (k : Nat) : Bridge.Bank.ready Bridge.Bank.seed (k+1)=Bridge.Bank.Shield.waitAt k := rfl
    rw [e 0,Bridge.Bank.Shield.firstWait]
    omega
  · rw [secondRank];exact (digits q r).2.1
  rw [secondRank];exact (digits q r).2.2

theorem armed (q r : Bool) : pair (arm q r) 0 q r := by
  unfold pair
  refine Bridge.Bank.Relay.equivalent (idle q r) ?_
  intro i l
  rw [show i=0 by omega,Bridge.Bank.Relay.record,firstRank,slot,if_neg (by decide)]
  exact (digits q r).1

end Rule30.WriteChain.Bank.Window
