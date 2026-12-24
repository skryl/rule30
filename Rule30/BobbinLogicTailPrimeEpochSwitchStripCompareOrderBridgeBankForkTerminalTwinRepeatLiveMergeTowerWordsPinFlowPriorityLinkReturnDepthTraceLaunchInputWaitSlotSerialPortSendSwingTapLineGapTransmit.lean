import Rule30.BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveMergeTowerWordsPinFlowPriorityLinkReturnDepthTraceLaunchInputWaitSlotSerialPortSendSwingTapLineGapAlternate
import Rule30.BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveMergeTowerWordsPinFlowPriorityLinkReturnDepthTraceLaunchInputWaitSlotSerialPortSendSwingTapLineGapRanks

/-! One literal input at relative depth seven changes
the earlier XOR, the next command, and the mode of later
searches. All cells beyond that input can vary freely. -/
namespace Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat.Live.Merge.Tower.Words.Pin.Flow.Priority.Link.Return.Depth.Trace.Launch.Input.Wait.Slot.Serial.Port.Send.Swing.Tap.Line.Gap

def high := Use.Range.setBit source (-55) true

def Mode (a : Row) (p : Bool) := Match a source (-55) ∧ a (-55)=p

theorem baseMode : Mode source false :=
  ⟨fun _ _ => rfl,prepared.blank _ (by decide)⟩

theorem highMode : Mode high true :=
  ⟨Use.Range.single _ _ _,by rw [high,Use.Range.setBit,if_pos rfl]⟩

theorem single (j : Int) (l : j≠ -55) : high j=source j := by
  rw [high,Use.Range.setBit,if_neg l]

variable {a : Row} {p : Bool} (r : Mode a p)
include r

theorem lower : Free source 1 a := by
  rw [Free,levelOne]
  exact fun j l => r.1 j (by unfold atDepth at *;omega)

theorem upper : Free source 2 a := by
  rw [Free,levelTwo];exact r.1

theorem literal : payload a (depth source 2)=p := by
  rw [levelTwo];exact r.2

theorem live (n : Nat) :
    let b := sample a 1 (2*n)
    Has b 5 ∧ command b 5=code source 1 ∧ written b 5=(laterMask source 1 ^^ p) := by
  have g := atLevel prepared (available prepared (lower r) (2*n))
  have m : payload a (depth source 1)=false := by
    rw [levelOne,payload,r.1 _ (by decide),prepared.blank _ (by decide)]
  have t : target a (depth source 1)=p := by rw [levelOne];exact r.2
  have c := first prepared (lower r) (2*n)
  rw [(evenCommand prepared 1 n).mpr adjacent,m,Bool.xor_false] at c
  have q := second prepared (lower r) (2*n)
  rw [fixedRoute prepared adjacent,direct prepared (lower r) m,t] at q
  rw [levelOne] at g c q
  exact ⟨g,c,q⟩

theorem linkMode (n : Nat) :
    let b := sample a 1 (2*n)
    let c := sample a 2 n
    Has b 5 ∧ Has c 6 ∧ command c 6=(written b 5 ^^ commandMask source 1) ∧
      (Has (next a 2 n) 7 ↔ p=true) := by
  obtain ⟨g,j,w⟩ := live r n
  have e : command (sample a 1 (2*n)) (depth source 1)=code source 1 := by
    rw [levelOne];exact j
  obtain ⟨b,c,q⟩ := nested prepared (available prepared (lower r) (2*n)) e adjacent
  rw [evenVisit,levelOne] at b c
  rw [later,evenVisit,levelOne,w] at q
  exact ⟨g,b,c,q.trans ((show ∀x y : Bool,(x ^^ y)≠x ↔ y=true by decide) _ _)⟩

end Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat.Live.Merge.Tower.Words.Pin.Flow.Priority.Link.Return.Depth.Trace.Launch.Input.Wait.Slot.Serial.Port.Send.Swing.Tap.Line.Gap
