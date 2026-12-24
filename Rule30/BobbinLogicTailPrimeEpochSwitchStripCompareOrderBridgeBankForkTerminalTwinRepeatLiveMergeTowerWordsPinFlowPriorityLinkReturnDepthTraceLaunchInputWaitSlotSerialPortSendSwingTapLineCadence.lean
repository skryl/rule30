import Rule30.BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveMergeTowerWordsPinFlowPriorityLinkReturnDepthTraceLaunchInputWaitSlotSerialPortSendSwingTapLineActions

/-! On the seed, without adding any pins, consecutive
visits to a level split according to the two-adic clock.
The following two generated depths classify both tests. -/
namespace Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat.Live.Merge.Tower.Words.Pin.Flow.Priority.Link.Return.Depth.Trace.Launch.Input.Wait.Slot.Serial.Port.Send.Swing.Tap.Line

def skipped (z : Row) (i n : Nat) := advance (sample z i (2*n+1)) i

theorem evenVisit (z : Row) (i n : Nat) :
    advance (sample z i (2*n)) i=sample z (i+1) n := by
  rw [advance,epochAt,epochAt,Depth.epoch,Depth.epoch,Bridge.add,
    ←Nat.mul_succ,show Nat.succ (2*(2*n)+1)=2*(2*n+1) by omega,←Nat.mul_assoc,
    Nat.mul_two,recurrence]

theorem oddVisit (z : Row) (i n : Nat) :
    skipped z i n=Depth.epoch z (block (i+2)) (n+1) := by
  rw [skipped,advance,epochAt,Depth.epoch,Depth.epoch,Bridge.add,
    ←Nat.mul_succ,show Nat.succ (2*(2*n+1)+1)=4*(n+1) by omega,←Nat.mul_assoc,
    recurrence,recurrence]
  rw [show block i*4=block i+block i+(block i+block i) by omega]

theorem after (z : Row) (i n : Nat) :
    later (sample z i (2*n)) i=skipped z i n := by
  rw [later,evenVisit,advance,epochAt,Depth.epoch,Bridge.add,oddVisit,Depth.epoch,
    ←Nat.mul_succ,show Nat.succ (2*n+1)=2*(n+1) by omega,←Nat.mul_assoc,Nat.mul_two,
    recurrence i.succ]

variable {z : Row} (h : Seed z)
include h

theorem sameLevel (i n d : Nat) :
    Has (sample z i n) d ↔ depth z i=d :=
  ⟨fun g => distinct (visit h.active h.blank i n) g,
    fun q => q ▸ visit h.active h.blank i n⟩

theorem gap (i : Nat) : depth z i+2≤depth z (i+2) := by
  have p := increase h.active h.blank i
  have q := increase h.active h.blank (i+1)
  rw [show i+1+1=i+2 by omega] at q
  omega

theorem bypass (i n : Nat) : ¬Has (skipped z i n) (depth z i+1) := by
  have v := gap h i
  intro q
  have c := q.one
  rw [oddVisit,Depth.matchEpoch (record h.active h.blank (i+2)) _ _
    (by unfold atDepth;omega),h.blank _ (by unfold atDepth;omega)] at c
  contradiction

theorem progressionAt (i n : Nat) :
    Has (skipped z i n) (depth z i+2) ↔ depth z (i+2)=depth z i+2 ∧ n%2=0 := by
  have v := gap h i
  rw [oddVisit]
  by_cases e : n%2=0
  · rw [show n+1=2*(n/2)+1 by omega,←epochAt,sameLevel h]
    simp [e]
  refine ⟨fun q => ?_,fun q => False.elim (e q.2)⟩
  have c := q.one
  rw [show n+1=2*(n/2+1) by omega,
    Depth.even (record h.active h.blank (i+2)) _ _ (by unfold atDepth;omega),
    h.blank _ (by unfold atDepth;omega)] at c
  contradiction

end Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat.Live.Merge.Tower.Words.Pin.Flow.Priority.Link.Return.Depth.Trace.Launch.Input.Wait.Slot.Serial.Port.Send.Swing.Tap.Line
