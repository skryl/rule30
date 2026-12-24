import Rule30.BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveMergeTowerWordsPinFlowPriorityLinkReturnDepthTraceLaunchInputWaitSlotSerialPortSendSwingTapLineSeek

/-! Every cell farther west than the XOR agrees with its
comparison-row evolution at the answer tick. This includes
all data arbitrarily far downstream. -/
namespace Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat.Live.Merge.Tower.Words.Pin.Flow.Priority.Link.Return.Depth.Trace.Launch.Input.Wait.Slot.Serial.Port.Send.Swing.Tap.Line.Seek
open Use (cell localStep)

def rate (m : Nat) := 2^(m+1)

variable {z : Row} {d : Nat} (g : Has z d)
include g

theorem through (t : Nat) (l : t≤lag d) (i : Nat) (a : 22+d<i) :
    cell z t i=cell (shadow z d) t i := by
  induction t generalizing i with
  | zero => rw [cell,cell,Bridge.zero,Bridge.zero,shadow,if_pos (by unfold atDepth;omega)]
  | succ t ih =>
    have p := maintained g (show t<lag d by omega)
    by_cases b : i=22+d+1
    · rw [b,Use.Range.left _ _ _ (by omega),p,(two g t).1,ih (by omega) _ (by omega)]
      simp
    by_cases c : i=22+d+2
    · rw [c,localStep _ _ (22+d),p,(two g t).2,ih (by omega) (22+d+2) (by omega)]
      simp
    rw [show i=i-2+2 by omega,localStep,localStep,
      ih (by omega) (i-2+2) (by omega),ih (by omega) (i-2+1) (by omega),
      ih (by omega) (i-2) (by omega)]

theorem free (i : Nat) (a : start d<i) :
    cell z (delay d) i=cell (shadow z d) (delay d) i := by
  unfold start at a
  rw [delay,show i=i-2+2 by omega,localStep,localStep,
    through g _ (Nat.le_refl _) (i-2+2) (by omega),
    through g _ (Nat.le_refl _) (i-2+1) (by omega),
    through g _ (Nat.le_refl _) (i-2) (by omega)]

theorem growth (m : Nat) :
    Fix (shadow z d) (rate m) (atDepth (start d+1+m)) := by
  induction m with
  | zero => exact fixed g
  | succ m ih =>
    rw [show rate (m+1)=rate m+rate m by unfold rate;rw [Nat.pow_succ,Nat.mul_two],
      show atDepth (start d+1+(m+1))=atDepth (start d+1+m)-1 by unfold atDepth;omega]
    exact Depth.twice ih

theorem restored {m : Nat} (w : rate m ∣ delay d) (i : Nat) (l : start d<i)
    (u : i≤start d+m) :
    cell z (delay d) i=z (atDepth i) := by
  obtain ⟨s,e⟩ := w
  rw [free g i l,cell,e,scale (growth g m) s _ (by unfold atDepth;omega),
    shadow,if_pos (by unfold start at l;unfold atDepth;omega)]

end Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat.Live.Merge.Tower.Words.Pin.Flow.Priority.Link.Return.Depth.Trace.Launch.Input.Wait.Slot.Serial.Port.Send.Swing.Tap.Line.Seek
