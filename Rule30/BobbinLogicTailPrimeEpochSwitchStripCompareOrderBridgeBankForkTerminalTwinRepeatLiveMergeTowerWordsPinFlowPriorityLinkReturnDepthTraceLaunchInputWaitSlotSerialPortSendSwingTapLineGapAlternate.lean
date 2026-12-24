import Rule30.BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveMergeTowerWordsPinFlowPriorityLinkReturnDepthTraceLaunchInputWaitSlotSerialPortSendSwingTapLineGapHold

/-! For a two-site gap a literal bit chooses between
alternating addresses and a fixed address with alternating
payload and command. No assumption on deeper data is used. -/
namespace Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat.Live.Merge.Tower.Words.Pin.Flow.Priority.Link.Return.Depth.Trace.Launch.Input.Wait.Slot.Serial.Port.Send.Swing.Tap.Line.Gap

def next (a : Row) (i n : Nat) := advance (sample a i n) i

variable {z a : Row} {i : Nat} (h : Seed z) (f : Free z i a)
  (g : depth z (i+1)=depth z i+2)
include h f g

theorem controls (n : Nat) :
    command (sample a i n) (depth z i)=(firstMask z i ^^ payload a (depth z i)) := by
  rcases states h f n with p|p
  · rw [test,if_neg (by omega)] at p
    exact congrArg Prod.fst p
  exact congrArg Prod.fst p

theorem toggle (n : Nat) :
    written (sample a i (2*n)) (depth z i)=(!written (sample a i (2*n+1)) (depth z i)) := by
  obtain ⟨p,q⟩ := twoGap h f g n
  exact (congrArg Prod.snd p).trans (congrArg Bool.not (congrArg Prod.snd q)).symm

theorem phase (b : payload a (depth z i)=false) (n : Nat) :
    (Has (next a i (2*n)) (depth z i+2) ↔ target a (depth z i)=false) ∧
    (Has (next a i (2*n+1)) (depth z i+2) ↔ target a (depth z i)=true) := by
  have p : written (sample a i (2*n+1)) (depth z i)=
      (low z i ^^ bias z a i) := congrArg Prod.snd (twoGap h f g n).2
  rw [next,next,secondTest h (available h f _),secondTest h (available h f _),
    controls h f g,controls h f g,b,Bool.xor_false,toggle h f g,p,direct h f b,low]
  exact (show ∀x y j : Bool,((j=j ∧ (!(x ^^ y))≠x) ↔ y=false) ∧
    ((j=j ∧ (x ^^ y)≠x) ↔ y=true) by decide) _ _ _

theorem accept (b : payload a (depth z i)=true) (n : Nat) :
    command (sample a i n) (depth z i)=code z i := by
  rw [controls h f g n,b,code]
  simp

theorem alternate (b : payload a (depth z i)=true) (n : Nat) :
    let d := depth z i+1
    let x := next a i (2*n)
    let y := next a i (2*n+1)
    Has x d ∧ Has y d ∧ payload x d=(!payload y d) ∧ command x d=(!command y d) ∧
      written x d=(target x d ^^ payload x d) ∧ written y d=(target y d ^^ payload y d) := by
  obtain ⟨r,u,_,j⟩ := relay (available h f (2*n)) h (accept h f g b _)
  obtain ⟨s,v,_,k⟩ := relay (available h f (2*n+1)) h (accept h f g b _)
  rw [toggle h f g] at u j
  have m : ∀x y : Bool,(!x ^^ y)=(!(x ^^ y)) := by decide
  refine ⟨r,s,?_,?_,Tap.xor r (enabled h (available h f _)),
    Tap.xor s (enabled h (available h f _))⟩
  · exact u.trans ((m _ _).trans (congrArg Bool.not v).symm)
  exact j.trans ((m _ _).trans (congrArg Bool.not k).symm)

end Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat.Live.Merge.Tower.Words.Pin.Flow.Priority.Link.Return.Depth.Trace.Launch.Input.Wait.Slot.Serial.Port.Send.Swing.Tap.Line.Gap
