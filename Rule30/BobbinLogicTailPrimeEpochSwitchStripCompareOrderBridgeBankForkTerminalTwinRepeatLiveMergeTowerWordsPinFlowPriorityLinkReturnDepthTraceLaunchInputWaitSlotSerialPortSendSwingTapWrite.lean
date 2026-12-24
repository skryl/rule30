import Rule30.BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveMergeTowerWordsPinFlowPriorityLinkReturnDepthTraceLaunchInputWaitSlotSerialPortSendSwingTapVisit

/-! At a selected marker the two cells behind it invert
in parallel until the crossing. Whether the signal passes
then depends only on its parity and the two launch cells. -/
namespace Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat.Live.Merge.Tower.Words.Pin.Flow.Priority.Link.Return.Depth.Trace.Launch.Input.Wait.Slot.Serial.Port.Send.Swing.Tap
open Use (cell localStep)

def pass (z : Row) (d : Nat) :=
  if d%2=1 then expect z else z (-48)

def payload (z : Row) (d : Nat) := z (atDepth (22+d+1))

def target (z : Row) (d : Nat) := z (atDepth (22+d+2))

def written (z : Row) (d : Nat) := cell z (lag d+1) (22+d+2)

variable {z : Row} {d t : Nat} (g : Has z d)
include g

theorem maintained (l : t<lag d) : cell z t (22+d)=true := by
  rw [Use.Range.diagonal,marker g t,quiet _ _ _ (by unfold lag at l;unfold atDepth;omega)]
  rfl

theorem crossing : cell z (lag d) (22+d)=(!pass z d) := by
  have q := g.pos
  rw [Use.Range.diagonal,marker g,pass]
  split
  · rw [show atDepth (22+d)+2*↑(lag d)= -47 by unfold lag atDepth;omega,
      expected _ _ (by unfold lag;omega)]
  rw [show atDepth (22+d)+2*↑(lag d)= -48 by unfold lag atDepth;omega,anchor]

theorem phase (l : t≤lag d) :
    cell z t (22+d+1)=flip (payload z d) t ∧
    cell z t (22+d+2)=flip (target z d) t := by
  induction t with
  | zero => simp [cell,Bridge.zero,payload,target,flip]
  | succ t ih =>
    obtain ⟨a,b⟩ := ih (by omega)
    rw [Use.Range.left _ _ _ (by omega),localStep z t (22+d),
      maintained g (by omega),a,b,advanceFlip,advanceFlip]
    simp

theorem result : written z d=
    (if pass z d then target z d ^^ payload z d else flip (target z d) (lag d+1)) := by
  obtain ⟨a,b⟩ := phase g (Nat.le_refl _)
  rw [written,localStep z (lag d) (22+d),a,b,crossing g,advanceFlip]
  cases pass z d <;> simp [Use.Range.parity]

theorem xor (b : z (-48)=true) : written z d=(target z d ^^ payload z d) := by
  rw [result g];simp [pass,expect,b]

end Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat.Live.Merge.Tower.Words.Pin.Flow.Priority.Link.Return.Depth.Trace.Launch.Input.Wait.Slot.Serial.Port.Send.Swing.Tap
