import Rule30.CopperGuardMeet

/-!
Restore the quiet branch at tick 444. A single bit at site −413
selects the other branch. Both physical words are covered from
tick zero by a 210-cell upper strip with blank right exterior.
-/
namespace Rule30.Copper.GuardMeet
open Rotor.Front.Pair.Compass
open Queue.Tower.Sentry.Canal
open Queue.Fast (Top)
open Ruler (frame)
open Watched.Control.Motion.Vault (Ray.walk)

def target := lay 0 4 0x16447d810d0c7
def base := Edge.rewind target 49 444
def pin : Int := -413
def start (b : Bool) : Row := fun i => if i=pin then b else base i
def prior (b : Bool) : Nat :=
  if b then 0x2d727d5dd0c03134aa395983656955727b1ec73c9f6c6cfacfd2c
  else 0x2d72755dd0c03134aa395983656955727b1ec73c9f6c6cfacfd2c
def upper (b : Bool) : Nat := if b then 0x5ae4f else 0x5ae4e

theorem panel : Coupler.Panel target 0 := by
  refine ⟨Queue.Tower.Sentry.Canal.lower _ _ _,?_⟩
  have a : ∀ i : Fin 30,
      Coupler.stock.testBit i.val=(0x16447d810d0c7:Nat).testBit i.val := by decide +kernel
  intro i h
  rw [target,Queue.Tower.Sentry.Canal.upper]
  exact a ⟨i,h⟩

theorem high : target 31=true := by
  rw [show (31:Int)=0+1+↑(30:Nat) from rfl,target,Queue.Tower.Sentry.Canal.upper]
  decide +kernel

theorem blank (i : Int) (l : 49<i) : target i=false := by
  rw [target,lay,if_neg (by omega)]
  exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le
    (show 0x16447d810d0c7<2^49 by decide +kernel)
    (Nat.pow_le_pow_right (by decide) (by omega)))

theorem restore : run base 444=target := (Edge.restored blank _).1

set_option maxRecDepth 12000 in
theorem limit (i : Int) (h : -395<i) : base i=false :=
  (Edge.restored blank 444).2 0 (Nat.zero_le _) i (by omega)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
theorem opening : Top base (-604) (prior true) := by
  apply Edge.recoverTop (t:=444) ⟨_,limit⟩
  have m : Ray.walk (prior true) 444=
      0x2c88fb021a18f89c989cf086f3f6f38ce50e090e6b9ec98fc9d47 := by decide +kernel
  rw [m]
  let z : Nat := 0x2c88fb021a18f89c989cf086f3f6f38ce50e090e6b9ec98fc9d47
  have t : ∀ i : Fin 161, ground 4 (160-i.val)=z.testBit i.val := by unfold z;decide +kernel
  intro i
  rw [frame,restore]
  by_cases e : i<161
  · rw [show (-604:Int)+↑i+↑(444:Nat)=0-↑(160-i:Nat) by omega,panel.1]
    exact t ⟨i,e⟩
  have a : z>>>161=0x16447d810d0c7 := by unfold z;decide +kernel
  rw [show (-604:Int)+↑i+↑(444:Nat)=0+1+↑(i-161:Nat) by omega,
    target,Queue.Tower.Sentry.Canal.upper,←a,Nat.testBit_shiftRight,show 161+(i-161)=i by omega]

theorem quiet : start true=base := by
  have e : base pin=true := opening 191
  funext i
  rw [start]
  split <;> simp_all

theorem seed (b : Bool) : Top (start b) (-604) (prior b) := by
  intro i
  cases b
  · have a : prior false=prior true ^^^ 2^191 := by decide +kernel
    rw [a,Nat.testBit_xor,Nat.testBit_two_pow,start]
    by_cases h : i=191
    · subst i;decide +kernel
    rw [if_neg (by unfold pin;omega),opening,decide_eq_false (by omega),Bool.xor_false]
  rw [quiet,opening]

theorem crown (b : Bool) : Top (start b) pin (upper b) := by
  have h := (seed b).higher 191
  rw [show prior b>>>191=upper b by cases b <;> decide +kernel] at h
  exact h

theorem one (i : Int) : start true i=(start false i ^^ decide (i=pin)) := by
  by_cases h : i=pin <;> simp [start,h]

end Rule30.Copper.GuardMeet
