import Rule30.BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveMergeTowerWordsPinFlowPriorityLinkReturnDepthTraceLaunchInputWaitSlotSerialPortSendSwingTapLineGapRelative

/-! The two computed traces are constant or alternating.
For a two-site gap the XOR answer changes on every visit
regardless of all cells initially west of the marker. -/
namespace Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat.Live.Merge.Tower.Words.Pin.Flow.Priority.Link.Return.Depth.Trace.Launch.Input.Wait.Slot.Serial.Port.Send.Swing.Tap.Line.Gap

def low (z : Row) (i : Nat) := secondMask z i (firstMask z i)

def test (z : Row) (i : Nat) :=
  if depth z (i+1)=depth z i+1 then code z i else firstMask z i

def answer (z : Row) (i : Nat) :=
  if depth z (i+1)=depth z i+1 then laterMask z i
  else if depth z (i+1)=depth z i+2 then !low z i else low z i

def pair (z a : Row) (i n : Nat) :=
  (command (sample a i n) (depth z i),written (sample a i n) (depth z i))

variable {z a : Row} {i : Nat} (h : Seed z)
include h

theorem evenTest (i n : Nat) :
    command (sample z i (2*n)) (depth z i)=test z i := by
  rw [test]
  split
  · exact (evenCommand h i n).mpr (by assumption)
  by_cases f : command (sample z i (2*n)) (depth z i)=firstMask z i
  · exact f
  have g := (evenCommand h i n).mp (selected.mp f)
  contradiction

theorem evenAnswer (i n : Nat) :
    written (sample z i (2*n)) (depth z i)=answer z i := by
  have b := evenSecond h i n
  dsimp only at b
  rw [answer]
  split
  · exact fixedRoute h (by assumption) _
  next l =>
    have q := evenTest h i n
    rw [test,if_neg l] at q
    rw [and_iff_right q] at b
    split
    · exact (show ∀x y : Bool,x≠y → x=(!y) by decide) _ _ (b.mpr (by assumption))
    by_cases c : written (sample z i (2*n)) (depth z i)=low z i
    · exact c
    have e := b.mp c
    contradiction

variable (f : Free z i a)
include f

theorem even (n : Nat) :
    pair z a i (2*n)=(test z i ^^ payload a (depth z i),answer z i ^^ bias z a i) := by
  rw [pair,first h f,second h f,evenTest h,evenAnswer h]

theorem odd (n : Nat) :
    pair z a i (2*n+1)=(firstMask z i ^^ payload a (depth z i),low z i ^^ bias z a i) := by
  rw [pair,first h f,second h f,oddCommand h,stable h]
  rfl

theorem twoStep (n : Nat) : pair z a i (n+2)=pair z a i n := by
  have q : n=2*(n/2) ∨ n=2*(n/2)+1 := by omega
  rcases q with q|q
  · conv => lhs;rw [q,show 2*(n/2)+2=2*(n/2+1) by omega,even h f]
    conv => rhs;rw [q,even h f]
  conv => lhs;rw [q,show 2*(n/2)+1+2=2*(n/2+1)+1 by omega,odd h f]
  conv => rhs;rw [q,odd h f]

theorem twoGap (e : depth z (i+1)=depth z i+2) (n : Nat) :
    pair z a i (2*n)=(firstMask z i ^^ payload a (depth z i),!(low z i ^^ bias z a i)) ∧
    pair z a i (2*n+1)=(firstMask z i ^^ payload a (depth z i),low z i ^^ bias z a i) := by
  refine ⟨?_,odd h f n⟩
  have l : depth z (i+1)≠depth z i+1 := by omega
  rw [even h f,test,answer,if_neg l,if_neg l,if_pos e]
  cases low z i <;> cases bias z a i <;> rfl

end Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat.Live.Merge.Tower.Words.Pin.Flow.Priority.Link.Return.Depth.Trace.Launch.Input.Wait.Slot.Serial.Port.Send.Swing.Tap.Line.Gap
