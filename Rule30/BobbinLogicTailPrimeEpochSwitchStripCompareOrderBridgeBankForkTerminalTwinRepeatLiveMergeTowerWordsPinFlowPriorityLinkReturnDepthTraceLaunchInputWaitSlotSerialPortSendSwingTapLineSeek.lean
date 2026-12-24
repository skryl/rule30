import Rule30.BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveMergeTowerWordsPinFlowPriorityLinkReturnDepthTraceLaunchInputWaitSlotSerialPortSendSwingTapLineSpanSweepBoard

/-! A comparison row for a marker selected at an arbitrary
depth. Keeping only the selected marker and its western data
makes that marker permanently high. -/
namespace Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat.Live.Merge.Tower.Words.Pin.Flow.Priority.Link.Return.Depth.Trace.Launch.Input.Wait.Slot.Serial.Port.Send.Swing.Tap.Line.Seek
open Use (cell localStep)

def shadow (z : Row) (d : Nat) : Row :=
  fun i => if i≤atDepth (22+d) then z i else false

def delay (d : Nat) := lag d+1

def start (d : Nat) := 22+d+2

theorem quiet (z : Row) (d t : Nat) (i : Int) (l : atDepth (22+d)<i) :
    Bridge.east (shadow z d) t i=false := by
  induction t generalizing i with
  | zero => rw [Bridge.zero,shadow,if_neg (by omega)]
  | succ t ih =>
    rw [Bridge.stepEast,ih _ l,ih _ (by omega),ih _ (by omega)]
    rfl

variable {z : Row} {d : Nat} (g : Has z d)
include g

theorem pin (t : Nat) : cell (shadow z d) t (22+d)=true := by
  induction t with
  | zero => rw [cell,Bridge.zero,shadow,if_pos (by omega),g.one]
  | succ t ih =>
    rw [cell,Bridge.stepEast,quiet z d t (atDepth (22+d)+1) (by omega),quiet z d t (atDepth (22+d)+2) (by omega)]
    simpa [cell,localRule] using ih

theorem two (t : Nat) :
    cell (shadow z d) (t+1) (22+d+1)=(!cell (shadow z d) t (22+d+1)) ∧
    cell (shadow z d) (t+1) (22+d+2)=(!cell (shadow z d) t (22+d+2)) := by
  rw [Use.Range.left _ _ _ (by omega),localStep _ _ (22+d),pin g]
  simp

theorem fixed :
    Fix (shadow z d) 2 (atDepth (start d+1)) := by
  intro i l
  by_cases u : atDepth (22+d)<i
  · rw [quiet _ _ _ _ u,shadow,if_neg (by omega)]
  have eq : ∀k : Nat,k≤2 → cell (shadow z d) 2 (22+d+k)=cell (shadow z d) 0 (22+d+k) := by
    intro k v
    have cases : k=0 ∨ k=1 ∨ k=2 := by omega
    rcases cases with rfl|rfl|rfl
    · exact (pin g 2).trans (pin g 0).symm
    · rw [(two g 1).1,(two g 0).1,Bool.not_not]
    rw [(two g 1).2,(two g 0).2,Bool.not_not]
  let k := (atDepth (22+d)-i).toNat
  have e := eq k (by unfold k;unfold start atDepth at *;omega)
  rw [cell,cell,Bridge.zero,show atDepth (22+d+k)=i by unfold k;unfold atDepth at *;omega] at e
  exact e

end Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat.Live.Merge.Tower.Words.Pin.Flow.Priority.Link.Return.Depth.Trace.Launch.Input.Wait.Slot.Serial.Port.Send.Swing.Tap.Line.Seek
