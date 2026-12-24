import Rule30.BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveMergeTowerWordsPinFlowPriorityLinkReturnDepthTraceLaunchInputWaitSlotSerialPortSendSwingTapLineRepeat

/-! At unbounded generated addresses the same eight finite
inputs realize both control paths. On one path W selects
the second candidate. On the other it drives a second XOR
whose old target can independently be either value. -/
namespace Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat.Live.Merge.Tower.Words.Pin.Flow.Priority.Link.Return.Depth.Trace.Launch.Input.Wait.Slot.Serial.Port.Send.Swing.Tap.Line

def Forward (z : Row) (i : Nat) (a : Row) (w v : Bool) :=
  let d := depth z i
  let b := advance a i
  Has a d ∧ command a d=code z i ∧ written a d=w ∧
  Has b (d+1) ∧ target b (d+1)=v ∧
  written b (d+1)=(v ^^ (w ^^ secondMask z i (code z i))) ∧
  command b (d+1)=(w ^^ commandMask z i) ∧
  (Has (later a i) (d+2) ↔ depth z (i+1)=d+1 ∧ w≠laterMask z i)

def Test (z : Row) (i : Nat) (a : Row) (w : Bool) :=
  let d := depth z i
  let b := advance a i
  Has a d ∧ command a d=firstMask z i ∧ written a d=w ∧
  ∃e : Nat,d+1<e ∧ Has b e ∧ First b (lag e) ∧ address b (lag e)=e ∧
    (e=d+2 ↔ w≠secondMask z i (firstMask z i))

variable {z a : Row} {i : Nat} {w v : Bool} (h : Seed z)
include h

theorem on (r : Ready z i a) (f : Data a i (depth z i) (code z i) w v) :
    Forward z i a w v := by
  obtain ⟨g,_,q,l⟩ := relay r h f.test
  have p := progression h r f.test
  rw [f.old,f.answer] at q
  rw [f.answer] at p l
  exact ⟨atLevel h r,f.test,f.answer,g,f.old,q,l,p⟩

theorem off (r : Ready z i a) (s : Stops a)
    (f : Data a i (depth z i) (firstMask z i) w v) :
    Test z i a w := by
  obtain ⟨e,p,g,l,u,b,c⟩ := chosen h r s
  have m : e≠depth z i+1 := fun q => b.mp q f.test
  rw [f.test,f.answer] at c
  exact ⟨atLevel h r,f.test,f.answer,e,by omega,g,l,u,c.trans (and_iff_right rfl)⟩

theorem paths (i n : Nat) (w v : Bool) :
    ∃a b : Row,Family z i a ∧ Family z i b ∧ Stops a ∧ Stops b ∧
      ∀m : Nat,Forward z i (sample a i (n+8*m)) w v ∧
        Test z i (sample b i (n+8*m)) w := by
  obtain ⟨a,g,s,q⟩ := recurrent h i n (code z i) w v
  obtain ⟨b,f,t,p⟩ := recurrent h i n (firstMask z i) w v
  exact ⟨a,b,g,f,s,t,fun m => ⟨on h (q m).1 (q m).2,
    off h (p m).1 (visits h f _) (p m).2⟩⟩

theorem arbitrary (limit : Nat) :
    ∃i : Nat,limit<depth z i ∧ lag (depth z i)+2≤block i ∧
      ∀n : Nat,∀w v : Bool,∃a b : Row,Family z i a ∧ Family z i b ∧ Stops a ∧ Stops b ∧
        ∀m : Nat,Forward z i (sample a i (n+8*m)) w v ∧
          Test z i (sample b i (n+8*m)) w :=
  ⟨limit,beyond h.active h.blank _,early h _,paths h limit⟩

end Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat.Live.Merge.Tower.Words.Pin.Flow.Priority.Link.Return.Depth.Trace.Launch.Input.Wait.Slot.Serial.Port.Send.Swing.Tap.Line
