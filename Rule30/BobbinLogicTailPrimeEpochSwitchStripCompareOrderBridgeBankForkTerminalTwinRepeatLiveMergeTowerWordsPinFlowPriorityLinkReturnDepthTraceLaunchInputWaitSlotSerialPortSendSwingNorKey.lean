import Rule30.BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveMergeTowerWordsPinFlowPriorityLinkReturnDepthTraceLaunchInputWaitSlotSerialPortSendSwingNorTimes

/-! Every possible pair on rays 20 and 21 occurs at an
aligned phase of the reference orbit. Ray 22 and all
higher depths are still arbitrary. -/
namespace Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat.Live.Merge.Tower.Words.Pin.Flow.Priority.Link.Return.Depth.Trace.Launch.Input.Wait.Slot.Serial.Port.Send.Swing.Nor
open Use (cell)

def core (p : Nat) := entry source (2*(32*p))

def index (w k : Bool) := w.toNat+2*k.toNat

def phase (z : Row) := index (z (atDepth 20)) (z (atDepth 21))

theorem back (p : Nat) : Loaded (core p) false := by
  obtain ⟨a,b,c⟩ := Swing.packed loaded (32*p)
  have g := addLane false p 0
  rw [Nat.add_zero] at g
  rw [g] at c
  have f := enters false
  have s : a=Swing.initial false := Nat.eq_of_testBit_eq (fun i => (c i).symm.trans (f i))
  rw [s] at b
  exact b

theorem values (w k : Bool) :
    let u := core (index w k)
    u (atDepth 20)=w ∧ u (atDepth 21)=k ∧ u (atDepth 22)=(w || k) := by
  have e (d : Nat) (l : d≤22) :
      core (index w k) (atDepth d)=wire start (32*index w k) d := by
    have t := read (32*index w k) 0 d l
    rw [cell,Bridge.zero,roll] at t
    exact t
  dsimp only
  rw [e 20 (by decide),e 21 (by decide),e 22 (by decide)]
  cases w <;> cases k <;> decide +kernel

theorem aligned {z : Row} (h : Loaded z false) :
    Match z (core (phase z)) (atDepth 22) := by
  intro i l
  have e := values (z (atDepth 20)) (z (atDepth 21))
  by_cases a : i=atDepth 20
  · subst i;exact e.1.symm
  by_cases b : i=atDepth 21
  · subst i;exact e.2.1.symm
  have q : -45≤i := by unfold atDepth at *;omega
  have g := (h (i+45).toNat).trans (back (phase z) (i+45).toNat).symm
  rwa [show -45+↑(i+45).toNat=i by omega] at g

end Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat.Live.Merge.Tower.Words.Pin.Flow.Priority.Link.Return.Depth.Trace.Launch.Input.Wait.Slot.Serial.Port.Send.Swing.Nor
