import Rule30.BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveMergeTowerWordsPinFlowPriorityLinkReturnDepthTraceLaunchInputWaitSlotSerialPortSendSwingTapLineGenerated
import Rule30.CouplerStripeRiseLimitMask

/-! Consecutive advances by one site are impossible.
Apply the adjacent-column theorem in the same physical frame. -/
namespace Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat.Live.Merge.Tower.Words.Pin.Flow.Priority.Link.Return.Depth.Trace.Launch.Input.Wait.Slot.Serial.Port.Send.Swing.Tap.Line.Gap
open Rule30.WriteChain.Switch.Register (right)
open Rule30.WriteChain.Select.Bank.Vote.Rise.Offset.Stop.Delay (Opp third)

theorem physical (z : Row) (t : Nat) (j : Int) :
    Rule30.WriteChain.Switch.Register.right z t j=Bridge.east z t j := by
  rw [Bridge.site,Rule30.WriteChain.Switch.Register.right,Int.add_comm]

theorem doubled (i : Nat) : block (i+1)=2*block i := by
  rw [recurrence,Nat.two_mul]

theorem evenBlock (i : Nat) : ∃n : Nat,block i=2*n := by
  exact ⟨262144*stride i,by unfold block period;omega⟩

variable {z : Row} (h : Seed z)
include h

theorem opposite (i : Nat) : Opp z (atDepth (22+depth z i)) (block i) := by
  have p := (bound h.active h.blank i).2.pos
  have r := record h.active h.blank i
  intro t
  rw [physical,physical,←Bridge.add,edge r.still,r.change,
    h.blank _ (by unfold atDepth;omega)]
  simp

theorem two (i : Nat) : depth z i+2<depth z (i+2) := by
  have l := increase h.active h.blank i
  have u := increase h.active h.blank (i+1)
  rw [show i+1+1=i+2 by omega] at u
  by_cases q : depth z i+2<depth z (i+2)
  · exact q
  have a : depth z (i+1)=depth z i+1 := by omega
  have b : depth z (i+2)=depth z i+2 := by omega
  have f := opposite h (i+1)
  rw [doubled,a,show atDepth (22+(depth z i+1))=atDepth (22+depth z i)-1 by
    unfold atDepth;omega] at f
  have c := Rule30.WriteChain.Select.Bank.Vote.Rise.Offset.Stop.Delay.third (opposite h i) f (evenBlock i)
  rw [physical,←doubled,←doubled,
    show atDepth (22+depth z i)-2=atDepth (22+depth z (i+2)) by unfold atDepth;omega,
    (record h.active h.blank (i+2)).change,h.blank _ (by unfold atDepth;omega)] at c
  contradiction

theorem excludes (i n : Nat) :
    ¬Has (skipped z i n) (depth z i+2) := by
  have l := two h i
  intro g
  have f := ((progressionAt h i n).mp g).1
  omega

theorem stable (i n : Nat) :
    written (sample z i (2*n+1)) (depth z i)=secondMask z i (firstMask z i) := by
  by_cases p : written (sample z i (2*n+1)) (depth z i)=secondMask z i (firstMask z i)
  · exact p
  have g := ((oddSecond h i n).mp p).1
  have l := two h i
  omega

theorem fixedRoute {i : Nat} (e : depth z (i+1)=depth z i+1) (n : Nat) :
    written (sample z i (2*n)) (depth z i)=laterMask z i := by
  by_cases p : written (sample z i (2*n)) (depth z i)=laterMask z i
  · exact p
  have g := ((Line.generated h e n).2.2.2.2.2.2.mp p).1
  have l := two h i
  omega

end Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat.Live.Merge.Tower.Words.Pin.Flow.Priority.Link.Return.Depth.Trace.Launch.Input.Wait.Slot.Serial.Port.Send.Swing.Tap.Line.Gap
