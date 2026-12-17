import Rule30.PentaTollSwiftWakeBellEther

/-!
A packed check over one finite light cone for the ten-tick gate
and its twenty-tick rerouting comparison. Bit k denotes moving ray
16−k. Bits 0 through 56 include the required dependence interval.
-/
namespace Rule30.Penta.Toll.Swift.Hold.Boot.Solo.Wake.Bell
open Carrier (ray Agree evolve advance)
open ZeroReturn.GrowingGate (ether patch)
set_option Elab.async false
set_option maxHeartbeats 2000000

def gate (a b : Bool) := a || !b

def word (a b : Bool) : Nat := 0x1c1c1c1c1c1c1c1+a.toNat*8192+b.toNat*2048

theorem packed (x : Row) (t r m : Nat)
    (h : ∀ i,i≤m+2*t → r.testBit i=x (16-↑i)) :
    ∀ i,i≤m → (evolve r t).testBit i=ray x t (16-↑i) := by
  induction t generalizing r x with
  | zero => rw [origin];exact h
  | succ t ih =>
    intro i l
    rw [evolve,Nat.add_comm,Carrier.add]
    apply ih (ray x 1) _ _ i l
    intro k g
    rw [Nat.testBit_xor,Nat.testBit_or,Nat.testBit_shiftRight,Nat.testBit_shiftRight,
      h _ (by omega),h _ (by omega),h _ (by omega),show 1=0+1 by decide,
      advance,origin,show (16:Int)-↑(0+1+k:Nat)=16-↑k-1 by omega,
      show (16:Int)-↑(2+k:Nat)=16-↑k-2 by omega]
    rfl

theorem ten (a b : Bool) :
    ∀ i,i≤36 → (evolve (word a b) 10).testBit i=ray (patch a b) 10 (16-↑i) := by
  have table : ∀ a b : Bool,∀ i : Fin 57,
      (word a b).testBit i.val=patch a b (16-↑i.val) := by decide +kernel
  exact packed _ _ _ _ (fun i v => table a b ⟨i,by omega⟩)

theorem tenLow (a b : Bool) (i : Int) (l : 0≤i) (g : i≤7) :
    ray (patch a b) 10 i=ether i := by
  have check : ∀ a b : Bool,∀ i : Fin 8,
      (evolve (word a b) 10).testBit (16-i.val)=ether i.val := by decide +kernel
  have r := (ten a b (16-i.toNat) (by omega)).symm
  rw [show (16:Int)-↑(16-i.toNat:Nat)=i by omega] at r
  exact r.trans ((check a b ⟨i.toNat,by omega⟩).trans (by simp [show max i 0=i by omega]))

theorem tenGate (a b : Bool) : ray (patch a b) 10 8=gate a b := by
  have check : ∀ a b : Bool,(evolve (word a b) 10).testBit 8=gate a b := by decide +kernel
  have r := ten a b 8 (by decide)
  rw [show (16:Int)-↑(8:Nat)=8 by decide] at r
  exact r.symm.trans (check a b)

def reroute := invert (ray (patch false true) 10) 8

theorem twenty :
    ∀ i,i≤16 → (evolve (evolve (word false true) 10 ^^^ 256) 10).testBit i=
      ray reroute 10 (16-↑i) := by
  have table : ∀ i : Fin 37,(256:Nat).testBit i.val=decide (i.val=8) := by decide +kernel
  apply packed
  intro i v
  have t : (256:Nat).testBit i=decide (i=8) := table ⟨i,by omega⟩
  rw [Nat.testBit_xor,ten _ _ _ (by omega),t,reroute,invert]
  by_cases e : i=8
  · simp [e]
  simp [e,show (16:Int)-↑i≠8 by omega]

theorem twentyGate (i : Int) (l : 0≤i) (g : i≤16) :
    ray reroute 10 i=(if i=16 then false else ether i) := by
  have check : ∀ i : Fin 17,
      (evolve (evolve (word false true) 10 ^^^ 256) 10).testBit (16-i.val)=
      (if (i.val:Int)=16 then false else ether i.val) := by decide +kernel
  have r := (twenty (16-i.toNat) (by omega)).symm
  rw [show (16:Int)-↑(16-i.toNat:Nat)=i by omega] at r
  exact r.trans ((check ⟨i.toNat,by omega⟩).trans (by simp [show max i 0=i by omega]))

end Rule30.Penta.Toll.Swift.Hold.Boot.Solo.Wake.Bell
