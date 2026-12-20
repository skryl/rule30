import Rule30.BobbinRelayBankDemo

/-!
A short controlled transfer with two simultaneous adjacent register
readings. This independent finite check uses its own widths and dates.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Bank.Demo
open Packet
set_option Elab.async false

def shortMask (c h : Bool) : Nat :=
  ((if c then 1016728 else 1019288) <<< 3) ||| ((if h then 144 else 152) <<< 25)

theorem original (c h : Bool) :
    let x := row (shortMask c h)
    run x 1 1=false ∧ run x 1 4=false ∧ run x 1 15=(!c) ∧
    run x 41 41=(h ^^ (c && h)) ∧ run x 41 44=(c && h) ∧
    run x 41 63=h ∧ run x 41 66=false := by
  have table (c h : Bool) :
      let x := shortMask c h
      (evolve x 1).testBit 0=false ∧ (evolve x 1).testBit 3=false ∧
      (evolve x 1).testBit 14=(!c) ∧
      (evolve x 41).testBit 0=(h ^^ (c && h)) ∧
      (evolve x 41).testBit 3=(c && h) ∧
      (evolve x 41).testBit 22=h ∧ (evolve x 41).testBit 25=false := by
    decide +revert +kernel
  simpa only [← atCell] using table c h

def revised (x : Row) : Row := fun j => (run x 1 j) ^^ decide (j=15)

theorem following (z i : Nat) :
    run (revised (row z)) 40 (↑(41:Nat)+↑i) =
      (evolve (evolve z 1 ^^^ (1 <<< 14)) 40).testBit i := by
  have base : Has (revised (row z)) 1 (i+1+2*40) (evolve z 1 ^^^ (1 <<< 14)) := by
    intro j _
    rw [revised,show 1+(↑j:Int) = ↑(1:Nat)+↑j by omega,atCell,Nat.testBit_xor,
      Nat.one_shiftLeft,Nat.testBit_two_pow]
    congr 2
    apply propext
    omega
  simpa using (base.after (m:=i+1) 40 (by omega) i (by omega)).symm

theorem opposite (c h : Bool) :
    let x := revised (row (shortMask c h))
    run x 40 41=(h ^^ (!c && h)) ∧ run x 40 44=(!c && h) ∧
    run x 40 63=h ∧ run x 40 66=false := by
  have table (c h : Bool) :
      let z := evolve (evolve (shortMask c h) 1 ^^^ (1 <<< 14)) 40
      z.testBit 0=(h ^^ (!c && h)) ∧ z.testBit 3=(!c && h) ∧
      z.testBit 22=h ∧ z.testBit 25=false := by
    decide +revert +kernel
  simpa only [← following] using table c h

end Rule30.ForwardLoom.Bobbin.Relay.Bank.Demo
