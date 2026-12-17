import Rule30.PentaTollSwiftWakeRingPacked

/-!
Two literal input bits in a fixed finite patch of the eight-cell
background. All other deviations are three constants. The patch
can be translated by any multiple of eight. The moving coordinates
used below place its origin at ray zero.
-/
namespace Rule30.Penta.Toll.Swift.Hold.Boot.Solo.Wake.Bell.Adder
open Carrier ZeroReturn.GrowingGate
open Ring.Example (core coreBit block)
set_option Elab.async false
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 4000

def input (b c : Bool) (j : Int) :=
  if j=3 then true else if j=5 then b else if j=12 then c else
    if j=17 then false else if j=19 then true else ether j

def seed (b c : Bool) := core ^^^ 2^1901 ^^^ (if b then 2^1899 else 0) ^^^
  (if c then 2^1892 else 0) ^^^ 2^1887 ^^^ 2^1885

def bits (b c : Bool) (t : Nat) := evolve (seed b c) t
def atRay (b c : Bool) (t : Nat) (j : Int) := (bits b c t).testBit (1904-j).toNat

theorem left (b c : Bool) : Agree 0 (input b c) ether := by
  intro j l
  rw [input,if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega)]

theorem launch (b c : Bool) : Launch (input b c) 16 20 := by
  have a : Input (input b c) true b := by
    intro j l
    simp only [input,patch,show j≠12 by omega,show j≠17 by omega,show j≠19 by omega,if_false]
  have g := bypass a
  exact ⟨left b c,by decide,by decide,g⟩

theorem bank (b c : Bool) : Nonempty (Ring.Bank (input b c) (clock 16 20)) :=
  Ring.bank (launch b c).growth rfl

theorem flag (v : Bool) (n i : Nat) :
    (if v then 2^n else 0 : Nat).testBit i=(v && decide (i=n)) := by
  cases v <;> simp [Nat.testBit_two_pow,eq_comm]

theorem bit (b c : Bool) (i : Nat) (l : i<3840) :
    (seed b c).testBit i=input b c (1904-↑i) := by
  by_cases h : i=1901 ∨ i=1899 ∨ i=1892 ∨ i=1887 ∨ i=1885
  · rcases h with rfl|rfl|rfl|rfl|rfl <;> cases b <;> cases c <;> decide +kernel
  rw [seed,Nat.testBit_xor,Nat.testBit_xor,Nat.testBit_xor,Nat.testBit_xor,Nat.testBit_xor,
    flag,flag,Nat.testBit_two_pow,Nat.testBit_two_pow,Nat.testBit_two_pow,coreBit i l,
    input,if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega)]
  simp [show i≠1901 by omega,show i≠1899 by omega,show i≠1892 by omega,
    show i≠1887 by omega,show i≠1885 by omega,eq_comm]

theorem accurate (b c : Bool) (t : Nat) (j : Int) (east : j≤1904)
    (west : 2*↑t-j<1936) : atRay b c t j=ray (input b c) t j := by
  have g := block (input b c) (seed b c) t 1904 (i:=(1904-j).toNat)
    (fun k l => bit b c k (by omega))
  rw [show (1904:Int)-↑t-↑(1904-j).toNat=j-↑t by omega] at g
  exact g

end Rule30.Penta.Toll.Swift.Hold.Boot.Solo.Wake.Bell.Adder
