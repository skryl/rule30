import Rule30.BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveMergeTowerWordsPinFlowPriorityLinkReturnDepthTraceLaunchInputWaitSlotSerialPortSendSwingTapLineSeekChain

/-! The depth-eight bit travels to a second marker. At every
sixteen further sites the nine western rays from the launch
header recur in the same phase. -/
namespace Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat.Live.Merge.Tower.Words.Pin.Flow.Priority.Link.Return.Depth.Trace.Launch.Input.Wait.Slot.Serial.Port.Send.Swing.Tap.Line.Seek.Wire
open Carrier (ray)

def distance (k : Nat) := 16*k+14

def clock (k : Nat) := 8*k+8

def pulse (e : Bool) : Row :=
  fun j => if j= -56 then e else decide (j= -48)

def phase (e : Bool) (v : Bool) := ray (pulse e) (if v then 4 else 0)

theorem empty (e : Bool) (t : Nat) (j : Int) (l : j< -56) : ray (pulse e) t j=false := by
  induction t generalizing j with
  | zero => simp [ray,Rule30.run,pulse,show j≠ -56 by omega,show j≠ -48 by omega]
  | succ t ih =>
    rw [Carrier.advance,ih _ (by omega),ih _ (by omega),ih _ l]
    rfl

theorem repeats (e : Bool) :
    Carrier.Agree (-48) (ray (pulse e) 8) (ray (pulse e) 4) := by
  have table : ∀e : Bool,∀i : Fin 9,ray (pulse e) 8 (-56+i.val)=ray (pulse e) 4 (-56+i.val) :=
    by decide +kernel
  intro j l
  by_cases q : j< -56
  · rw [empty _ _ _ q,empty _ _ _ q]
  let i : Fin 9 := ⟨(j+56).toNat,by omega⟩
  rw [show j= -56+↑i.val by unfold i;dsimp;omega]
  exact table _ _

theorem periodic (e : Bool) (n : Nat) :
    Carrier.Agree (-48) (ray (pulse e) (4*n+4)) (ray (pulse e) 4) := by
  induction n with
  | zero => exact fun _ _ => rfl
  | succ n ih =>
    intro j l
    rw [Nat.mul_succ,Carrier.add _ (4*n+4) 4,ih.after 4 j l,←Carrier.add]
    exact repeats e _ l

theorem control (e : Bool) (k : Nat) :
    Carrier.Agree (-48) (ray (pulse e) (8*k)) (phase e (decide (0<k))) := by
  cases k with
  | zero => exact fun _ _ => rfl
  | succ k =>
    rw [show 8*(k+1)=4*(2*k+1)+4 by omega,phase,decide_eq_true (by omega),if_pos rfl]
    exact periodic _ _

end Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat.Live.Merge.Tower.Words.Pin.Flow.Priority.Link.Return.Depth.Trace.Launch.Input.Wait.Slot.Serial.Port.Send.Swing.Tap.Line.Seek.Wire
