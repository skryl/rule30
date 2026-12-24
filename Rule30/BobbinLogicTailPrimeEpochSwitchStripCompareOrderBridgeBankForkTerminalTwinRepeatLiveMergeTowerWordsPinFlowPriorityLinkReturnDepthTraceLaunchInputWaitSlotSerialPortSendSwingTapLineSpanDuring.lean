import Rule30.BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveMergeTowerWordsPinFlowPriorityLinkReturnDepthTraceLaunchInputWaitSlotSerialPortSendSwingTapLineSpanData

/-! The signal can be followed throughout the preceding
period. In particular, the same ray at an arbitrarily
early lower-level crossing predicts the actual operation. -/
namespace Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat.Live.Merge.Tower.Words.Pin.Flow.Priority.Link.Return.Depth.Trace.Launch.Input.Wait.Slot.Serial.Port.Send.Swing.Tap.Line.Span
open Use (cell)

def window (a : Row) (j n : Nat) := Depth.epoch a (block j) n

def start (z : Row) (i : Nat) := block i+(lag (depth z i)+1)

def earlyBit (z a : Row) (i k n : Nat) :=
  cell (window a (stage i k) n) (start z i) (22+depth z (stage i k))

def earlySign (z : Row) (i k : Nat) := !cell z (start z i) (22+depth z (stage i k))

variable {z a : Row} {i k j : Nat} (h : Seed z)
include h

theorem through (f : In z j a) (n t : Nat) :
    bit (receive a j n) (depth z j)=
      (cell (window a j n) t (22+depth z j) ^^ !cell z t (22+depth z j)) := by
  have g := tracking (repeated h f n) (block j) t
  rw [(record h.active h.blank j).change,Bool.xor_true] at g
  rw [bit,receive,Depth.epoch,Nat.mul_succ,←Bridge.add]
  exact g

theorem firstVisit (f : In z (stage i k) a) (n : Nat) :
    Ready z i (advance (window a (stage i k) n) i) := by
  have u := farther h i k
  intro l q
  exact carried (repeated h f n) (block i) l (by unfold atDepth at *;omega)

theorem sent (f : In z (stage i k) a) (n : Nat) :
    let v := advance (window a (stage i k) n) i
    let t := lag (depth z i)
    let d := depth z (stage i k)
    Has v (depth z i) ∧ First v t ∧
    cell v (t+1) (22+d)=earlyBit z a i k n ∧
    bit (receive a (stage i k) n) d=(earlyBit z a i k n ^^ earlySign z i k) := by
  have g := atLevel h (firstVisit h f n)
  refine ⟨g,(hit g).1,?_,through h f n (start z i)⟩
  rw [cell,advance,Bridge.add];rfl

theorem lagged (i k : Nat) : start z i+k<block (stage i k) := by
  have l := Line.early h i
  induction k with
  | zero =>
    rw [stage,Nat.add_zero,recurrence,start];omega
  | succ k ih =>
    rw [show stage i (k+1)=stage i k+1 by unfold stage;omega,recurrence]
    have g := long (stage i k)
    omega

theorem sameData (f : In z (stage i k) a) (n : Nat) :
    (earlyBit z a i k n ^^ earlySign z i k)=(signal z a i k n ^^ polarity z i k) :=
  (sent h f n).2.2.2.symm.trans (transmit h f n)

end Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat.Live.Merge.Tower.Words.Pin.Flow.Priority.Link.Return.Depth.Trace.Launch.Input.Wait.Slot.Serial.Port.Send.Swing.Tap.Line.Span
