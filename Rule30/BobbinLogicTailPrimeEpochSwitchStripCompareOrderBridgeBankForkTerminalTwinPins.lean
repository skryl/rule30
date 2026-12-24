import Rule30.BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTerminalTwinPulse

/-! The two local gates have disjoint inputs. The common
western seed and the memory outlet are restored independently
of all initial cells above the memory. -/
namespace Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin
open Carrier (ray Agree)
open Clock (Root)
set_option maxHeartbeats 2000000

def literalCheck (a b c d : Bool) :=
  let x := code a b c d
  x.testBit 0 &&
  (x.testBit 53204 == a) && (x.testBit 53203 == b) &&
  (x.testBit 58285 == c) && (x.testBit 58284 == d) &&
  ((evolve x 1).testBit 53204 == nor a b) &&
  ((evolve x 3).testBit 58287 == nor c d) &&
  (word x 3 58287 == word (code a b true true) 3 58287) &&
  (word (code false false c d) 3 58288 == word (ref (nor c d)) 3 58288)

theorem verified : ∀a b c d : Bool,literalCheck a b c d=true := by decide +kernel

structure Prepared (x : Row) (a b c d : Bool) : Prop where
  marker : Root x
  first : x 53204=a
  second : x 53203=b
  third : x 58285=c
  fourth : x 58284=d
  west : ray x 1 53204=nor a b
  east : ray x 3 58287=nor c d
  lower : Agree 58286 (ray x 3) (ray (input a b true true) 3)

theorem prepared (a b c d : Bool) : Prepared (input a b c d) a b c d := by
  have g := verified a b c d
  simp only [literalCheck,Bool.and_eq_true,beq_iff_eq] at g
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨z,h⟩,i⟩,j⟩,k⟩,w⟩,e⟩,l⟩,_⟩ := g
  exact ⟨root _ z,h,i,j,k,(atRay _ 1 53204).trans w,(atRay _ 3 58287).trans e,same l⟩

theorem aligned (c d : Bool) : Agree 58287 (ray (input false false c d) 3)
    (ray (tape (ref (nor c d))) 3) := by
  have h := verified false false c d
  simp only [literalCheck,Bool.and_eq_true,beq_iff_eq] at h
  exact same h.2

private theorem single (u : Bool) (k n : Nat) (g : n≠k) :
    (u.toNat <<< k).testBit n=false := by
  rw [Nat.testBit_shiftLeft]
  by_cases e : k≤n
  · rw [decide_eq_true e,Bool.true_and]
    have a : u.toNat<2^1 := by cases u <;> decide
    exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le a
      (Nat.pow_le_pow_right (by decide) (by omega)))
  rw [decide_eq_false e,Bool.false_and]

theorem fixed (a b c d : Bool) (j : Int) (p : j≠53204) (q : j≠53203)
    (r : j≠58285) (s : j≠58284) :
    input a b c d j=input false false false false j := by
  rw [input,input,tape,tape]
  split
  · rfl
  simp only [code,Nat.testBit_xor,Nat.testBit_or,single _ 53204 j.toNat (by omega),
    single _ 53203 j.toNat (by omega),single _ 58285 j.toNat (by omega),
    single _ 58284 j.toNat (by omega)]

theorem finite (a b c d : Bool) (j : Int) (l : j<0 ∨ 58287<j) :
    input a b c d j=false := by
  rw [input,tape]
  split
  · rfl
  have v : 58287<j := by omega
  simp only [code,word,Nat.testBit_xor,Nat.testBit_or,Nat.testBit_and,
    Plan.Packed.ones_bit,decide_eq_false (by omega : ¬ j.toNat<58288),
    single _ 53204 j.toNat (by omega),single _ 53203 j.toNat (by omega),
    single _ 58285 j.toNat (by omega),single _ 58284 j.toNat (by omega),
    Bool.and_false,Bool.or_false,Bool.xor_false]

end Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin
