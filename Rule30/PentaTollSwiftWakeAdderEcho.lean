import Rule30.PentaTollSwiftWakeAdderResult

/-!
A shorter placement of the identical input patch. In this finite
example both answer bits travel back to the original stationary
comparison. Independent changes of either of the adjacent generated
outputs reverse exactly the corresponding received bit, including
when both are changed. This example concerns a particular sample,
not the first report of that comparison.
-/
namespace Rule30.Penta.Toll.Swift.Hold.Boot.Solo.Wake.Bell.Adder.Echo
open Carrier
set_option Elab.async false
set_option maxHeartbeats 5500000
set_option maxRecDepth 8192
set_option exponentiation.threshold 4000
set_option synthInstance.maxSize 512

def short (b c : Bool) := move (input b c) 168

def changed (b c s k : Bool) (i : Int) :=
  run (short b c) 643 i ^^ (decide (i= -359) && s) ^^ (decide (i= -358) && k)

def wire (b c s k : Bool) := bits b c 643 ^^^ (if s then 2^1788 else 0) ^^^
  (if k then 2^1787 else 0)

def endBit (b c s k : Bool) (i : Int) :=
  (evolve (wire b c s k) 350).testBit (1079-i).toNat

theorem source (b c : Bool) :
    run (short b c) 643 (-359)=(b ^^ c) ∧ run (short b c) 643 (-358)=(b && c) := by
  have v : ∀ b c : Bool,atRay b c 643 116=(b ^^ c) ∧ atRay b c 643 117=(b && c) := by
    decide +kernel
  have g := v b c
  rw [accurate _ _ _ _ (by decide) (by decide),accurate _ _ _ _ (by decide) (by decide),
    ray,ray] at g
  rw [short,shift,shift]
  exact g

theorem line (b c s k : Bool) (i : Nat) (l : i≤1788) :
    (wire b c s k).testBit i=changed b c s k (1429-↑i) := by
  have g := accurate b c 643 (1904-↑i) (by omega) (by omega)
  rw [atRay,show (1904-(1904-↑i):Int).toNat=i by omega,ray] at g
  rw [wire,Nat.testBit_xor,Nat.testBit_xor,g,flag,flag,changed,short,shift,
    show (1904:Int)-↑i-↑(643:Nat)=1429-↑i-168 by omega]
  simp only [show ((1429:Int)-↑i= -359)=(i=1788) by apply propext;omega,
    show ((1429:Int)-↑i= -358)=(i=1787) by apply propext;omega,Bool.and_comm]

theorem finalBit (b c s k : Bool) (i : Int) (l : -9≤i) (u : i≤0) :
    endBit b c s k i=run (changed b c s k) 350 i := by
  have g := Ring.Example.block (changed b c s k) (wire b c s k) 350 1429
    (i:=(1079-i).toNat) (fun j v => line b c s k j (by omega))
  rwa [show (1429:Int)-↑(350:Nat)-↑(1079-i).toNat=i by omega] at g

theorem independent (b c s k : Bool) :
    channels (run (changed b c s k) 350) 0=((b && c) ^^ k,(b ^^ c) ^^ s) := by
  have table : ∀ b c s k : Bool,channels (endBit b c s k) 0=((b && c) ^^ k,(b ^^ c) ^^ s) := by
    decide +kernel
  have g := table b c s k
  rw [channels,finalBit _ _ _ _ _ (by decide) (by decide),
    finalBit _ _ _ _ _ (by decide) (by decide),finalBit _ _ _ _ _ (by decide) (by decide),
    finalBit _ _ _ _ _ (by decide) (by decide)] at g
  exact g

theorem received (b c : Bool) :
    channels (run (short b c) 993) 0=(b && c,b ^^ c) := by
  have h : changed b c false false=run (short b c) 643 := by funext i;simp [changed]
  have v := independent b c false false
  rw [h,←run_add,Bool.xor_false,Bool.xor_false] at v
  exact v

end Rule30.Penta.Toll.Swift.Hold.Boot.Solo.Wake.Bell.Adder.Echo
