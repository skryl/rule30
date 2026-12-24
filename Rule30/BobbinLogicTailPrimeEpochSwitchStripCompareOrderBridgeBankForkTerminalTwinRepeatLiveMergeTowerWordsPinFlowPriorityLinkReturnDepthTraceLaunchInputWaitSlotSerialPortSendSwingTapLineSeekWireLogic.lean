import Rule30.BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveMergeTowerWordsPinFlowPriorityLinkReturnDepthTraceLaunchInputWaitSlotSerialPortSendSwingTapLineSeekWirePacked

/-! At any distance 14 + 16k, the same local interaction
produces a remote controlled NOT and an XOR. The next literal
bit then consumes both answers without an intervention. -/
namespace Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat.Live.Merge.Tower.Words.Pin.Flow.Priority.Link.Return.Depth.Trace.Launch.Input.Wait.Slot.Serial.Port.Send.Swing.Tap.Line.Seek.Wire
open Carrier (ray)
open Use (cell)

def initial (z : Row) (k : Nat) (e : Bool) :=
  let d := distance k
  code e (decide (0<k)) (payload z d) (target z d) (data z d 1) (data z d 2)

def result (z : Row) (k : Nat) (i : Nat) :=
  cell z (clock k) (start (distance k)+i)

def Act (z : Row) (k : Nat) (e x y a b : Bool) :=
  let d := distance k
  let r := y ^^ x
  let s := a ^^ (e && x)
  result z k 0=r ∧ result z k 1=s ∧ result z k 2=b ∧
    cell z (clock k+1) (start d+2)=(b ^^ (s || r))

variable {z : Row} {k : Nat} {e : Bool} (g : Pair z k e)
include g

theorem layout (i : Nat) (l : i≤18) :
    ray z (8*k) (-48-i)=(initial z k e).testBit i := by
  by_cases q : i<14
  · rw [front g _ (by omega) (by omega)]
    exact lower _ _ _ _ _ _ i q
  have h := upper e (decide (0<k)) (payload z (distance k)) (target z (distance k))
    (data z (distance k) 1) (data z (distance k) 2)
  have cases : i=14 ∨ i=15 ∨ i=16 ∨ i=17 ∨ i=18 := by omega
  rcases cases with rfl|rfl|rfl|rfl|rfl
  · exact (marker g).trans h.1.symm
  · exact (literal g 1 (by decide)).trans h.2.1.symm
  · exact (literal g 2 (by decide)).trans h.2.2.1.symm
  · exact (literal g 3 (by decide)).trans h.2.2.2.1.symm
  exact (literal g 4 (by decide)).trans h.2.2.2.2.symm

theorem wire (i : Nat) (l : i≤2) :
    result z k i=(advance (initial z k e) 8).testBit i := by
  rw [result,Use.Range.diagonal,
    show atDepth (start (distance k)+i)+2*↑(clock k)= -48-i by
      unfold atDepth start distance clock;omega]
  exact valid (layout g) 8 i (by omega)

theorem gate :
    let d := distance k
    Act z k e (payload z d) (target z d) (data z d 1) (data z d 2) := by
  have h := crossing e (decide (0<k)) (payload z (distance k)) (target z (distance k))
    (data z (distance k) 1) (data z (distance k) 2)
  have q := (wire g 0 (by decide)).trans h.1
  have r := (wire g 1 (by decide)).trans h.2.1
  have p := (wire g 2 (by decide)).trans h.2.2
  refine ⟨q,r,p,?_⟩
  rw [result,Nat.add_zero] at q
  rw [result] at r p
  rw [Use.localStep,p,r,q]

end Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat.Live.Merge.Tower.Words.Pin.Flow.Priority.Link.Return.Depth.Trace.Launch.Input.Wait.Slot.Serial.Port.Send.Swing.Tap.Line.Seek.Wire
