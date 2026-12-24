import Rule30.BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveMergeTowerWordsPinFlowPriorityLinkReturnDepthTraceLaunchInputWaitSlotSerialPortSendSwingTapLineCadence

/-! The seed can supply the control and answer itself.
A gap of one permits alternation at the first test. A gap
of two permits alternation at the second. A consecutive
triple gives two successive choices on this same orbit. -/
namespace Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat.Live.Merge.Tower.Words.Pin.Flow.Priority.Link.Return.Depth.Trace.Launch.Input.Wait.Slot.Serial.Port.Send.Swing.Tap.Line

variable {z : Row} (h : Seed z)
include h

theorem evenCommand (i n : Nat) :
    command (sample z i (2*n)) (depth z i)=code z i ↔ depth z (i+1)=depth z i+1 := by
  rw [←selected,←firstTest h (here h i (2*n)),evenVisit,sameLevel h]

theorem evenSecond (i n : Nat) :
    let a := sample z i (2*n)
    command a (depth z i)=firstMask z i ∧ written a (depth z i)≠secondMask z i (firstMask z i)
      ↔ depth z (i+1)=depth z i+2 := by
  dsimp only
  rw [←secondTest h (here h i (2*n)),evenVisit,sameLevel h]

theorem oddCommand (i n : Nat) :
    command (sample z i (2*n+1)) (depth z i)=firstMask z i := by
  by_cases q : command (sample z i (2*n+1)) (depth z i)=firstMask z i
  · exact q
  exact False.elim (bypass h i n ((firstTest h (here h i (2*n+1))).mpr q))

theorem oddSecond (i n : Nat) :
    written (sample z i (2*n+1)) (depth z i)≠secondMask z i (firstMask z i)
      ↔ depth z (i+2)=depth z i+2 ∧ n%2=0 := by
  have g := secondTest h (here h i (2*n+1))
  rw [and_iff_right (oddCommand h i n)] at g
  exact g.symm.trans (progressionAt h i n)

theorem generated {i : Nat} (l : depth z (i+1)=depth z i+1) (n : Nat) :
    let a := sample z i (2*n)
    let b := sample z (i+1) n
    let d := depth z i
    Has a d ∧ command a d=code z i ∧ Has b (d+1) ∧
    command b (d+1)=(written a d ^^ commandMask z i) ∧
    written b (d+1)=(target b (d+1) ^^ (written a d ^^ secondMask z i (code z i))) ∧
    (Has (later a i) (d+2) ↔ written a d≠laterMask z i) ∧
    (written a d≠laterMask z i ↔ depth z (i+2)=d+2 ∧ n%2=0) := by
  have e := (evenCommand h i n).mpr l
  have r := here h i (2*n)
  obtain ⟨g,_,f,c⟩ := relay r h e
  rw [evenVisit] at g f c
  have q := (nested h r e l).2.2
  have p := q
  rw [after] at p
  exact ⟨atLevel h r,e,g,c,f,q,p.symm.trans (progressionAt h i n)⟩

end Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat.Live.Merge.Tower.Words.Pin.Flow.Priority.Link.Return.Depth.Trace.Launch.Input.Wait.Slot.Serial.Port.Send.Swing.Tap.Line
