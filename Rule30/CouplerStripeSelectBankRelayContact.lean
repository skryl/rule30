import Rule30.CouplerStripeSelectBankRelayFlight

/-! At the 01 event the new D is a second, later point on
the same physical path. Its propagation to the receiver has zero
XOR mask. Changes strictly west of the sent D cannot affect the
new D at the other end. -/
namespace Rule30.WriteChain.Select.Bank.Relay
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

open Carrier (ray)
open Quartet (Source)
open Strip.Head.Train.Compare.Order.Bridge.Bank

def Fire (x : Row) (i t : Nat) (q : Bool) :=
  Visit x i t q true ∧ Command (ray x (t+2)) (↑i+4) q ∧
    ray x (t+2) (↑i+3)=q ∧ ray x (t+3) (↑i+5)=(!q)

def Emits (x : Row) (j t v : Nat) (q : Bool) :=
  t<v ∧ Fire x j v q ∧ ∀u,t<u → u<v → ¬flag x j u

structure Contact (x : Row) (i j t d : Nat) (q r : Bool) : Prop where
  start : Fire x i t q
  gate : Write x i j t d q r false false
  pulse : Rail.mask (ray x (t+2)) (i+4) (d-2)=false
  right : Direct x (i+4) j (t+2) (d-2) r false false

variable {x : Row} {s i j h t d : Nat} {q r : Bool}

theorem fire (g : Source x s j h) (l : s≤t) (f : flag x j t) (e : ray x t j=q) :
    Fire x j t q := by
  have b := attempt g l q true ⟨e,f⟩
  exact ⟨b,issue b⟩

theorem contact (g : Source x s j h) (l : s≤t+d)
    (a : Fire x i t q) (e : ray x (t+d) j=r)
    (f : feed x (t+d) j=q) (m : mode x j (t+d)=false)
    (c : j=i+2*d+2) (b : 2≤d) : Contact x i j t d q r := by
  have v : feed x (t+d) j=(q ^^ false) := by rwa [Bool.xor_false]
  have k : Write x i j t d q r false false := write g l ⟨a.1.1,e,v⟩ m
  have y : t+2+(d-2)=t+d := by omega
  have h : Write x (i+4) j (t+2) (d-2) q r false false := by
    apply write g (by omega)
    · unfold Rail.inputs
      rw [y]
      refine ⟨?_,e,v⟩
      rw [Trio.bit,show (↑(i+4:Nat):Int)=↑i+4 by omega]
      exact a.2.1.1
    rwa [y]
  have w := masked h (by omega)
  exact ⟨a,k,w.1,w.2⟩

theorem physical (a : Contact x i j t d q r) :
    ray x (t+d+1) j=(q ^^ r) ∧
    memory x j (t+d+2)=(q && !r,!q) ∧
    (r=false → Visit x j (t+d+1) q false) := by
  simpa [Trio.bit, result] using And.intro a.gate.updated
    (And.intro a.gate.pair a.gate.matched)

end Rule30.WriteChain.Select.Bank.Relay
