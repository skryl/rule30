import Rule30.BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveMergeTowerWordsPinFlowPriorityLinkReturnDepthTraceLaunchInputWaitSlotSerialPortSendSwingTapLineSeekWireData

/-! A finite crossing calculation in the west-moving frame.
Bit i represents the ray from minus 48 minus i. Two initial
bits per tick suffice beyond the three measured rays. -/
namespace Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat.Live.Merge.Tower.Words.Pin.Flow.Priority.Link.Return.Depth.Trace.Launch.Input.Wait.Slot.Serial.Port.Send.Swing.Tap.Line.Seek.Wire
open Carrier (ray)

def header (e v : Bool) : Nat := if e then (if v then 400 else 257) else 1

def code (e v x y z u : Bool) : Nat :=
  header e v + 16384 + 32768*x.toNat + 65536*y.toNat + 131072*z.toNat + 262144*u.toNat

def step (p : Nat) := (p >>> 2) ^^^ ((p >>> 1) ||| p)

def advance (p : Nat) : Nat → Nat
  | 0 => p
  | t+1 => step (advance p t)

theorem valid {z : Row} {p s width : Nat}
    (h : ∀i : Nat,i≤width → ray z s (-48-i)=p.testBit i) (t i : Nat) (l : 2*t+i≤width) :
    ray z (s+t) (-48-i)=(advance p t).testBit i := by
  induction t generalizing i with
  | zero => exact h i (by omega)
  | succ t ih =>
    rw [show s+(t+1)=s+t+1 by omega,Carrier.advance,
      show (-48:Int)-i-2= -48-↑(i+2:Nat) by omega,
      show (-48:Int)-i-1= -48-↑(i+1:Nat) by omega,
      ih (i+2) (by omega),ih (i+1) (by omega),ih i (by omega),
      advance,step,Nat.testBit_xor,Nat.testBit_or,Nat.testBit_shiftRight,Nat.testBit_shiftRight]
    simp only [localRule,Nat.add_comm]

theorem lower (e v x y z u : Bool) (i : Nat) (l : i<14) :
    phase e v (-48-i)=(code e v x y z u).testBit i := by
  have a : ∀e v : Bool,∀i : Fin 14,phase e v (-48-i.val)=(header e v).testBit i.val :=
    by decide +kernel
  have b : ∀e v x y z u : Bool,∀i : Fin 14,
      (header e v).testBit i.val=(code e v x y z u).testBit i.val := by decide +kernel
  exact (a e v ⟨i,l⟩).trans (b e v x y z u ⟨i,l⟩)

theorem upper : ∀e v x y z u : Bool,
    let p := code e v x y z u
    p.testBit 14=true ∧ p.testBit 15=x ∧ p.testBit 16=y ∧
    p.testBit 17=z ∧ p.testBit 18=u := by decide +kernel

theorem crossing : ∀e v x y z u : Bool,
    let p := advance (code e v x y z u) 8
    p.testBit 0=(y ^^ x) ∧ p.testBit 1=(z ^^ (e && x)) ∧ p.testBit 2=u :=
  by decide +kernel

end Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat.Live.Merge.Tower.Words.Pin.Flow.Priority.Link.Return.Depth.Trace.Launch.Input.Wait.Slot.Serial.Port.Send.Swing.Tap.Line.Seek.Wire
