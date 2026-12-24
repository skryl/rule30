import Rule30.BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveMergeTowerWordsPinFlowPriorityLinkReturnDepthTraceLaunchInputWaitSlotSerialPortSendSwingTapLineSpanRoute

/-! An empty interval on the rising side of the address
leaves a controlled operation in the actual row. The enable
is exactly the earlier signal up to its fixed polarity. -/
namespace Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat.Live.Merge.Tower.Words.Pin.Flow.Priority.Link.Return.Depth.Trace.Launch.Input.Wait.Slot.Serial.Port.Send.Swing.Tap.Line.Span
open Use (cell)
open Use.Carry (Blank Chain)

def old (a : Row) (d : Nat) := a (atDepth (22+d+3))

def Running (z a : Row) (i k n count : Nat) :=
  let b := receive a (stage i k) n
  let d := depth z (stage i k)
  let u := signal z a i k n ^^ polarity z i k
  Use.Carry.Chain b 0 (21+d) count u (payload b d) (target b d) (old b d)

theorem initial (a : Row) (d : Nat) :
    Use.Carry.Has a 0 (21+d) (bit a d) (payload a d) (target a d) (old a d) := by
  constructor <;> rw [cell,Bridge.zero]
  · rw [bit,show 21+d+1=22+d by omega]
  · rw [payload,show 21+d+2=22+d+1 by omega]
  · rw [target,show 21+d+3=22+d+2 by omega]
  rw [old,show 21+d+4=22+d+3 by omega]

variable {z a : Row} {i k j d count : Nat} (h : Seed z)
include h

theorem silent (f : In z j a) (n t : Nat) (l : 2*t<d) (u : d<depth z j) :
    cell (receive a j n) t (22+d)=false := by
  have p := carried (repeated h f (n+1)) t (atDepth (22+d)) (by unfold atDepth;omega)
  have q := Tap.quiet z t (atDepth (22+d)+2*↑t) (by unfold atDepth;omega)
  rw [same h,←Use.Range.diagonal] at q
  exact p.trans q

theorem quiet (f : In z j a) (n t : Nat) (l : 2*t+2<depth z j) :
    Blank (receive a j n) t (21+depth z j) := by
  refine ⟨by omega,?_,?_⟩
  · rw [show 21+depth z j=22+(depth z j-1) by omega]
    exact silent h f _ _ (by omega) (by omega)
  rw [show 21+depth z j-1=22+(depth z j-2) by omega]
  exact silent h f _ _ (by omega) (by omega)

theorem execute (f : In z (stage i k) a) (n : Nat) (l : 4*count<depth z (stage i k)) :
    Running z a i k n count := by
  rw [Running,←transmit h f]
  apply Use.Carry.repeated _ _ (initial _ _)
  intro t v
  rw [Nat.zero_add]
  exact quiet h f n t (by omega)

theorem anyLength (i count : Nat) :
    let k := 4*count
    ∀a : Row,In z (stage i k) a → ∀n : Nat,Running z a i k n count := by
  have g := farther h i (4*count)
  exact fun _ f n => execute h (count:=count) f n (by omega)

end Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat.Live.Merge.Tower.Words.Pin.Flow.Priority.Link.Return.Depth.Trace.Launch.Input.Wait.Slot.Serial.Port.Send.Swing.Tap.Line.Span
