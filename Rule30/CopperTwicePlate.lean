import Rule30.CopperPadResult

/-! A contact after two completed writes. At eleven ticks before
contact the last 112 required sites are fixed up to one input pin.
At contact the shared moving ray holds the generated head. -/
namespace Rule30.Copper.Twice
open Rotor.Front.Pair.Compass.Queue
open Tower.Sentry.Canal
open Fast (Top)
open Watched.Control.Motion.Vault (Ray.walk)

def targetRow := lay 0 4 0x25d810d0c7
def prior (b : Bool) : Nat :=
  if b then 0x788fe7fb2a2f1a4951951f93a8e2 else 0x780fe7fb2a2f1a4951951f93a8e2
def strip (b : Bool) : Nat :=
  if b then 0x4b1d3da18f89c989cf086f3f6f38 else 0x4bb021a18f89c989cf086f3f6f38
def rays (b : Bool) : Nat := if b then 0xf1 else 0xf0
def crest (b : Bool) : Nat := if b then 0x42fca15c48 else 0x422af87d2c

theorem prepared : Coupler.Panel targetRow 0 := by
  refine ⟨Tower.Sentry.Canal.lower _ _ _,?_⟩
  have a : ∀ i : Fin 30,
      Coupler.stock.testBit i.val=(0x25d810d0c7:Nat).testBit i.val := by decide +kernel
  intro i h
  rw [targetRow,Tower.Sentry.Canal.upper]
  exact a ⟨i,h⟩

theorem high : targetRow 31=true := by
  rw [show (31:Int)=0+1+↑(30:Nat) from rfl,targetRow,Tower.Sentry.Canal.upper];decide

theorem top : Top targetRow (-72) (strip false) := by
  have a : ∀ i : Fin 73, ground 4 (72-i.val)=(strip false).testBit i.val :=
    by decide +kernel
  intro i
  by_cases e : i<73
  · rw [show (-72:Int)+↑i=0-↑(72-i:Nat) by omega,prepared.1]
    exact a ⟨i,e⟩
  have z : strip false>>>73=0x25d810d0c7 := by decide +kernel
  rw [show (-72:Int)+↑i=0+1+↑(i-73:Nat) by omega,targetRow,Tower.Sentry.Canal.upper,
    ←z,Nat.testBit_shiftRight,show 73+(i-73)=i by omega]

theorem blank (i : Int) (l : 38<i) : targetRow i=false := by
  obtain ⟨k,rfl⟩ : ∃ k : Nat, i= -72+↑k := ⟨(i+72).toNat,by omega⟩
  rw [top]
  exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le
    (show strip false<2^111 by decide +kernel)
    (Nat.pow_le_pow_right (by decide) (by omega)))

theorem eleven (b : Bool) : Ray.walk (prior b) 11=strip b := by
  cases b <;> decide +kernel

theorem isolated (b : Bool) (i : Nat) :
    (prior b).testBit i=(if i=103 then b else (prior false).testBit i) := by
  by_cases e : i=103
  · subst i;cases b <;> decide +kernel
  rw [if_neg e]
  cases b with
  | false => rfl
  | true =>
    rw [show prior true=prior false ^^^ 2^103 by decide +kernel,Nat.testBit_xor,
      Nat.testBit_two_pow,decide_eq_false (show ¬103=i by omega),Bool.xor_false]

end Rule30.Copper.Twice
