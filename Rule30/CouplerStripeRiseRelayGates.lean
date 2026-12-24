import Rule30.CouplerStripeRiseRelayPhase

/-! Every odd half-period gives a NAND control. Every even
one gives an OR control at the very same physical target. These
are raw one-tick writes for arbitrary western continuations. -/
namespace Rule30.WriteChain.Select.Bank.Vote.Rise.Offset.Stop.Delay.Relay
open Switch.Register (right Shared)
open Switch.Register (Cycle)
open Depth (spot slot)
attribute [local irreducible] Switch.Register.right
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

def Gated (x : Row) (i : Int) (t : Nat) (b : Bool) :=
  (right x t i || right x t (i-1))=b ∧
  right x (t+1) (i-2)=(right x t (i-2) ^^ b)

def Writes (x : Row) (m : Nat) (i : Int) (e : Nat) (u z : Bool) :=
  ∀n,Gated x i (beat m e true n) (!(u && z)) ∧
    Gated x i (beat m e false n) (u || z) ∧
    right x (beat m e u n) i=false ∧ right x (beat m e u n) (i-1)=(z ^^ u)

variable {m n e t : Nat} {i : Int} {x : Row} {u z b : Bool}

theorem gate (h : (right x t i || right x t (i-1))=b) : Gated x i t b := by
  refine ⟨h,?_⟩
  rw [Switch.Register.advance,show i-2+1=i-1 by omega,Int.sub_add_cancel,
    Bool.or_comm,h]

theorem Pins.nand (p : Pins x i e u z) (h : Setup m i e) (n : Nat) :
    Gated x i (beat m e true n) (!(u && z)) := by
  apply gate
  rw [p.marker h]
  cases u with
  | false => rfl
  | true =>
    rw [p.xor h]
    cases z <;> rfl

theorem Pins.disjoin (p : Pins x i e u z) (h : Setup m i e) (n : Nat) :
    Gated x i (beat m e false n) (u || z) := by
  apply gate
  rw [p.marker h]
  cases u with
  | false =>
    rw [p.xor h]
    cases z <;> rfl
  | true => rfl

theorem circuit (p : Pins x i e u z) (h : Setup m i e) : Writes x m i e u z :=
  fun n => ⟨p.nand h n,p.disjoin h n,by rw [p.marker h,Bool.xor_self],p.xor h n⟩

end Rule30.WriteChain.Select.Bank.Vote.Rise.Offset.Stop.Delay.Relay
