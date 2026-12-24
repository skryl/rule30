import Rule30.BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveMergeTowerWordsPinFlowPriorityLinkReturnDepthTraceLaunchInputWaitSlotSerialPortSendSwingNorMuxBlock

/-! Start the selector at its read phase. A fixed 58-cell
word suffices. The four data cells are now completely literal,
and the whole remaining western half-row is free. -/
namespace Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat.Live.Merge.Tower.Words.Pin.Flow.Priority.Link.Return.Depth.Trace.Launch.Input.Wait.Slot.Serial.Port.Send.Swing.Tap
open Nor (Bits)
open Nor.Mux (Register)

def key := 0x3a6f09b21cbac73

def Active (z : Row) := Frame z (-45) key

def period : Nat := 524288

def turn (z : Row) (n : Nat) := Bridge.east z (period*n)

def regs (z : Row) := Nor.Mux.start (z (atDepth 20)) (z (atDepth 21))
  (z (atDepth 22)) (z (atDepth 23))

def ctrl (z : Row) := Nor.Mux.preset (z (atDepth 20)) (z (atDepth 21))
  (z (atDepth 22)) (z (atDepth 23))

def armed (z : Row) := Bridge.east (ctrl z) 366

def sent (z : Row) := Use.cell z 24960 23

theorem packed : travel (initial false) 366=key := by decide +kernel

theorem start {z : Row} (h : Loaded z false) : Active (Bridge.east z 366) := by
  unfold Active
  rw [←packed]
  exact flow h _

theorem reload {z : Row} (h : Loaded z false) : Loaded (Bridge.east z period) false := by
  obtain ⟨a,b,c⟩ := Swing.packed h 32
  rw [show lane false 32=lane false 0 by decide] at c
  have e : a=initial false :=
    Nat.eq_of_testBit_eq (fun i => (c i).symm.trans (enters false i))
  rw [e] at b
  exact b

theorem control (z : Row) : Active (armed z) := start (Nor.Mux.prepare _ _ _ _)

theorem agree {z y : Row} (a : Active z) (b : Active y) : Match z y (atDepth 20) := by
  intro i l
  have g := (a (i+45).toNat).trans (b (i+45).toNat).symm
  rwa [show -45+↑(i+45).toNat=i by unfold atDepth at l;omega] at g

theorem restored {z : Row} (h : Active z) : Active (Bridge.east z period) := by
  have a := start (reload (Nor.Mux.prepare (z (atDepth 20)) (z (atDepth 21))
    (z (atDepth 22)) (z (atDepth 23))))
  rw [Bridge.add,Nat.add_comm,←Bridge.add] at a
  intro i
  exact (carried (agree h (control z)) period _ (by unfold atDepth;omega)).trans (a i)

end Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat.Live.Merge.Tower.Words.Pin.Flow.Priority.Link.Return.Depth.Trace.Launch.Input.Wait.Slot.Serial.Port.Send.Swing.Tap
