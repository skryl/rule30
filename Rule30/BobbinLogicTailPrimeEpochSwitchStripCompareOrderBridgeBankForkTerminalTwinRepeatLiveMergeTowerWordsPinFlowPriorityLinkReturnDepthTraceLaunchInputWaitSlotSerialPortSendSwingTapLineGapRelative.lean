import Rule30.BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveMergeTowerWordsPinFlowPriorityLinkReturnDepthTraceLaunchInputWaitSlotSerialPortSendSwingTapLineGapCancel

/-! At each level leave the entire tail free beyond the
future marker. All these tails change the two output traces
only by two constant bits, even when observed at later times. -/
namespace Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat.Live.Merge.Tower.Words.Pin.Flow.Priority.Link.Return.Depth.Trace.Launch.Input.Wait.Slot.Serial.Port.Send.Swing.Tap.Line.Gap
open Use (cell)

def Free (z : Row) (i : Nat) (a : Row) :=
  Match a z (atDepth (22+depth z i+1))

def bias (z a : Row) (i : Nat) :=
  written (sample a i 0) (depth z i) ^^ written (sample z i 0) (depth z i)

variable {z a : Row} {i : Nat}

theorem free (g : Family z i a) : Free z i a :=
  fun j l => g j (Or.inr (by unfold atDepth at *;omega))

theorem advanceAt (a : Row) (i n t k : Nat) :
    cell (sample a i n) t k=cell a (block i*(2*n+1)+t) k := by
  rw [epochAt,Depth.epoch,cell,cell,Bridge.add]

variable (h : Seed z) (f : Free z i a)
include h f

theorem available (n : Nat) : Ready z i (sample a i n) :=
  fun j l => (carried f (period*index i n) j l).trans (here h i n j l)

theorem track (t : Nat) :
    cell a t (22+depth z i+1)=
      (cell z t (22+depth z i+1) ^^ payload a (depth z i)) := by
  rw [cell,cell,edge f,h.blank _ (by unfold atDepth;omega),Bool.xor_false]
  rfl

theorem first (n : Nat) :
    command (sample a i n) (depth z i)=
      (command (sample z i n) (depth z i) ^^ payload a (depth z i)) := by
  rw [command,command,advanceAt,advanceAt,track h f]

theorem repeats (n t : Nat) :
    (cell (sample a i n) t (22+depth z i+2) ^^ cell (sample z i n) t (22+depth z i+2))=
    (cell (sample a i 0) t (22+depth z i+2) ^^ cell (sample z i 0) t (22+depth z i+2)) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have v : Match a z (atDepth (22+depth z i)-1) := by
      rw [show atDepth (22+depth z i)-1=atDepth (22+depth z i+1) by unfold atDepth;omega]
      exact f
    have q := cancel v (opposite h i) (evenBlock i) (block i*(2*n+1)+t)
    rw [difference,difference,
      show atDepth (22+depth z i)-2=atDepth (22+depth z i+2) by unfold atDepth;omega] at q
    have l : block i*(2*(n+1)+1)+t=2*block i+(block i*(2*n+1)+t) := by
      rw [show 2*(n+1)+1=2+(2*n+1) by omega,Nat.mul_add,Nat.mul_comm _ 2,Nat.add_assoc]
    rw [←ih,advanceAt,advanceAt,advanceAt,advanceAt,l]
    exact q

theorem second (n : Nat) :
    written (sample a i n) (depth z i)=
      (written (sample z i n) (depth z i) ^^ bias z a i) := by
  have g := repeats h f n (lag (depth z i)+1)
  exact (show ∀x y v : Bool,(x ^^ y)=v → x=(y ^^ v) by decide) _ _ _ g

end Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat.Live.Merge.Tower.Words.Pin.Flow.Priority.Link.Return.Depth.Trace.Launch.Input.Wait.Slot.Serial.Port.Send.Swing.Tap.Line.Gap
