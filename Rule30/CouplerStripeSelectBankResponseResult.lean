import Rule30.CouplerStripeSelectBankResponseChain
import Rule30.CouplerStripeSelectBankResponseLiteral

/-! An unknown one-bit command fixes the net hold or toggle
choice on the first subsequent emission at every generated rank.
With full lower restoration, each such operation can be read again
on the previous physical result. -/
namespace Rule30.WriteChain.Select.Bank.Response
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

open Gate (Op)
open Rule30.WriteChain.Bank.Degree (Word)
open Strip.Head.Train.Compare.Order.Bridge.Bank (tap)
open Cascade (index)

attribute [local irreducible] Carrier.ray Cascade.index Dispatch.build Dispatch.atLoad Dispatch.emits

theorem directPin (n : Nat) (w : Word) (y : Row) (m bound : Nat) (l : n<m) :
    ∃u e,bound≤u ∧ ∀z,
      Relay.Fire (row n w y z) (tap n) 0 z ∧ Operation (row n w y z) 0 m u (z ^^ e) := by
  let t := max (ready (row n w y false) (row n w y true) 0 0 m) bound
  have h (z : Bool) : Strip.Head.Train.Compare.Order.Bridge.Bank.installed
      (row n w y z) 0 n w (id z ^^ false) := by
    rw [Bool.xor_false]
    exact source n w y z
  obtain ⟨u,e,b,_,c⟩ := program (f:=row n w y) (d:=id) h l (by decide)
    (u:=t) (Nat.le_max_left _ _)
  exact ⟨u,e,Nat.le_trans (Nat.le_max_right _ _) b,fun z => ⟨launchBit _ _ _ _,c z⟩⟩

theorem generated (xs : List Op) (n : Nat) (v : Word) (m bound : Nat) (l : n<m)
    (a : Gate.follow xs false≠Gate.follow xs true) :
    ∃u e,bound≤u ∧ firstDate xs n v m bound≤u ∧ u<firstDate xs n v m bound+interval m ∧
      ∀z,Uses xs n v m u e z ∧ ∀r,Chain xs n v m u e z r := by
  obtain ⟨u,e,b,c,d,g⟩ := paired xs n v m bound l a
  exact ⟨u,e,b,c,d,fun z => ⟨g z,chain (g z)⟩⟩

theorem opposite (xs : List Op) (a : Gate.follow xs false≠Gate.follow xs true) (e : Bool)
    (p : Nat) : (delay p (Gate.follow xs false ^^ e),delay p (Gate.follow xs true ^^ e))=
      (p,p+p) ∨ (delay p (Gate.follow xs false ^^ e),delay p (Gate.follow xs true ^^ e))=
      (p+p,p) := by
  have m : (Gate.follow xs false ^^ e)≠(Gate.follow xs true ^^ e) :=
    fun z => a (Bool.xor_left_inj.mp z)
  generalize (Gate.follow xs false ^^ e)=b at *
  generalize (Gate.follow xs true ^^ e)=c at *
  cases b <;> cases c <;> simp [delay] at *

end Rule30.WriteChain.Select.Bank.Response
