import Rule30.BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTerminalSwitch

/-! Four literal inputs in a common finite patch. By tick three
the first outlet computes NOR. By tick eight the second outlet
computes AND. The first gate selects the early terminal or enables
the second gate to select between the two later terminals. -/
namespace Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal
open Carrier (ray Agree)
open Clock (Root Tap)
open Plan.Packed (ones ones_bit)
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 603584

def pins (a b c d : Bool) := (a.toNat <<< 482607) ||| (b.toNat <<< 482606) |||
  (c.toNat <<< 603581) ||| (d.toNat <<< 603578)

def code (a b c d : Bool) := word middle 0 603584 ||| pins a b c d

def input (a b c d : Bool) := tape (code a b c d)

def gate (x : Nat) (a b c d : Bool) :=
  x.testBit 0 &&
  (x.testBit 482607 == a) && (x.testBit 482606 == b) &&
  (x.testBit 603581 == c) && (x.testBit 603578 == d) &&
  (word x 3 482609 == word early 3 482609) &&
  ((evolve x 3).testBit 482609 == (!(a || b))) &&
  ((evolve x 8).testBit 603583 == (c && d)) &&
  (a || b || (word x 8 603583 == word middle 8 603583))

theorem gates : ∀a b c d : Bool,gate (code a b c d) a b c d=true := by decide +kernel

theorem finite (a b c d : Bool) (j : Int) (l : j<0 ∨ 603583<j) :
    input a b c d j=false := by
  rw [input,tape]
  split
  · rfl
  have h : code a b c d<2^603584 := by
    cases a <;> cases b <;> cases c <;> cases d <;> decide +kernel
  exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le h
    (Nat.pow_le_pow_right (by decide) (by omega)))

theorem literal (a b c d : Bool) :
    let x := input a b c d
    x 482607=a ∧ x 482606=b ∧ x 603581=c ∧ x 603578=d := by
  have f := gates a b c d
  simp only [gate,Bool.and_eq_true,beq_iff_eq] at f
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨_,p⟩,q⟩,r⟩,s⟩,_⟩,_⟩,_⟩,_⟩ := f
  exact ⟨p,q,r,s⟩

theorem values (a b c d : Bool) :
    first (input a b c d)=(!(a || b)) ∧ second (input a b c d)=(c && d) := by
  have f := gates a b c d
  simp only [gate,Bool.and_eq_true,beq_iff_eq] at f
  obtain ⟨⟨⟨_,p⟩,q⟩,_⟩ := f
  exact ⟨(atRay _ 3 482609).trans p,(atRay _ 8 603583).trans q⟩

theorem configured (a b c d : Bool) : Ready (input a b c d) := by
  have f := gates a b c d
  simp only [gate,Bool.and_eq_true,beq_iff_eq] at f
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨z,_⟩,_⟩,_⟩,_⟩,w⟩,_⟩,_⟩,e⟩ := f
  refine ⟨root _ z,same w,?_⟩
  intro h
  rw [(values a b c d).1] at h
  have g : (a || b)=false := by simpa using h
  rw [g,Bool.false_or,beq_iff_eq] at e
  exact same e

def address (a b c d : Bool) :=
  if a || b then 527724 else if c && d then 645655 else 634886

theorem computed (a b c d : Bool) : Tap (input a b c d) 16 (address a b c d) := by
  have h := switch (configured a b c d)
  rw [destination,(values a b c d).1,(values a b c d).2] at h
  rw [address]
  cases a <;> cases b <;> exact h

end Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal
