import Rule30.BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTerminalTwinSelection

/-! A 32-tick reload protocol. All three commands return the
whole prefix below the passive outlet to the same phase.
The pulse waveform is independent of the old stored bit. -/
namespace Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat
open Carrier (ray Agree)
set_option maxHeartbeats 2000000
set_option exponentiation.threshold 58273

abbrev Command := Option Bool

def apply (p : Command) (q : Bool) := p.getD q

def mask : Command → Nat
  | none => 0
  | some true => 1 <<< 58271
  | some false => 1 <<< 58272

def marker (p : Command) (q : Bool) := word (ref q) 0 58288 ^^^ mask p

def starts (p : Command) (q : Bool) := tape (marker p q)

theorem reset (p : Command) (q : Bool) :
    word (marker p q) 32 58288=word (ref (apply p q)) 0 58288 := by
  rcases p with _|b
  · cases q <;> decide +kernel
  cases b <;> cases q <;> decide +kernel

theorem returns (p : Command) (q : Bool) :
    Agree 58287 (ray (starts p q) 32) (tape (ref (apply p q))) := by
  intro j l
  have h := same (reset p q) j l
  rw [physical _ 0,evolve] at h
  exact h

theorem independent (p : Command) (q : Bool) :
    Agree 58286 (starts p q) (starts p false) := by
  have f : word (marker p q) 0 58287=word (marker p false) 0 58287 := by
    rcases p with _|b
    · cases q <;> decide +kernel
    cases b <;> cases q <;> decide +kernel
  intro j l
  have h := same f j l
  rw [physical _ 0,physical _ 0,evolve,evolve] at h
  exact h

theorem untouched (p : Command) (q : Bool) (j : Int) (l : 58273≤j) (h : j≤58287) :
    starts p q j=tape (ref q) j := by
  have f : (mask p).testBit j.toNat=false := by
    have u : mask p<2^58273 := by
      rcases p with _|b
      · decide +kernel
      cases b <;> decide +kernel
    exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le u
      (Nat.pow_le_pow_right (by decide) (by omega)))
  rw [starts,tape,tape,marker,Nat.testBit_xor,f,Bool.xor_false,word,evolve,
    Nat.testBit_and,Plan.Packed.ones_bit,decide_eq_true (by omega),Bool.and_true]

end Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat
