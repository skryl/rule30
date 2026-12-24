import Rule30.BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveMergeTowerWordsPinFlowPriorityLinkReturnDepthTraceLaunchInputWaitSlotSerialPortRoute
import Rule30.BobbinLogicDepthCarryPins

/-! The control bit that clocks the comparison also selects
a simultaneous two-tick operation on a fourth writable bit.
Equality of the two intervening operands is required. -/
namespace Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat.Live.Merge.Tower.Words.Pin.Flow.Priority.Link.Return.Depth.Trace.Launch.Input.Wait.Slot.Serial.Port
open Use (cell localStep)
open Use.Carry (Has)

variable {v w : Row} {t d n : Nat} {u x y z : Bool}

theorem operation (a : Has v t d u x y z) :
    cell v (t+2) (d+4)=(z ^^ Use.Carry.gate (u || cell v t d) x y) := by
  rw [localStep v (t+1) (d+2),localStep v t (d+2),localStep v t (d+1),
    localStep v t d,a.old,a.compare,a.drive,a.enable]
  exact (show ∀u x y z c : Bool,
    ((z ^^ (y || x)) ^^ ((y ^^ (x || u)) || (x ^^ (u || c))))=
      (z ^^ Use.Carry.gate (u || c) x y) by decide) _ _ _ _ _

theorem here (v : Row) (t d : Nat) : wire v t (atDepth d)=cell v t (d+1) := by
  rw [wire,cell,show atDepth d-1=atDepth (d+1) by unfold atDepth;omega]

structure Writes (v : Row) (n d : Nat) (c u x y z : Bool) : Prop where
  meeting : Contact v n (lag d) (atDepth d)
  before : Has (entry v n) (lag d) d u x y z
  signal : bit (entry v n) (lag d) (atDepth d)=c
  level : c=false ↔ Alarm v n
  after : output (entry v n) (lag d) (atDepth d)=(u ^^ c)
  target : cell (entry v n) (lag d+2) (d+4)=(z ^^ Use.Carry.gate (u || c) x y)

theorem action (h : Controller v) (f : Ends v) {e : Nat} (b : Top v (n-1) d)
    (m : Mark (entry v n) e) (g : d≤e) (a : Has (entry v n) (lag d) d u x y z) :
    Writes v n d (decide (d<e)) u x y z := by
  have q := (recordRead h f b m g).1
  have p := value (returnAt h _) m g
  obtain ⟨l,_,_,r⟩ := sense h f q
  rw [bit,p] at l r
  rw [here,a.enable] at r
  refine ⟨q,a,p,l,r,?_⟩
  rw [operation a,cell,p]

theorem load (v : Row) (n d : Nat) (u x y z : Bool) :
    ∃w : Row,Use.Range.RangeOf v w d 4 ∧ Has (entry w n) (lag d) d u x y z := by
  obtain ⟨w,a,r,_⟩ := Use.Carry.assignments v (8192*n) 0 (lag d) d u x y z
  rw [epoch,Nat.mul_zero,Nat.zero_add,Nat.mul_one] at r
  exact ⟨w,a,r⟩

end Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat.Live.Merge.Tower.Words.Pin.Flow.Priority.Link.Return.Depth.Trace.Launch.Input.Wait.Slot.Serial.Port
