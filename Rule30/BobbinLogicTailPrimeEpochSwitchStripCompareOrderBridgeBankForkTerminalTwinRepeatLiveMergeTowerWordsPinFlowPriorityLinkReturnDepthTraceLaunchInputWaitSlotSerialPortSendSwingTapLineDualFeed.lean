import Rule30.BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveMergeTowerWordsPinFlowPriorityLinkReturnDepthTraceLaunchInputWaitSlotSerialPortSendSwingTapLineSeekWirePhysical
import Rule30.BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveMergeTowerWordsPinFlowPriorityLinkReturnDepthTraceLaunchInputWaitSlotSerialPortSendSwingTapLineDualWords

/-! Four freely chosen bits on one finite selector layout.
A single finite record generates infinitely many copies of a
comparison and its two operands in an actual packet stream. -/
namespace Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat.Live.Merge.Tower.Words.Pin.Flow.Priority.Link.Return.Depth.Trace.Launch.Input.Wait.Slot.Serial.Port.Send.Swing.Tap.Line.Dual.Feed
open Carrier (ray)

def raw (e x y : Bool) := e.toNat+64+128*x.toNat+256*y.toNat

def board (u e x y : Bool) : Row := fun j =>
  if j≤ -56 then (raw e x y).testBit (-56-j).toNat else
  if j= -55 then u else Gap.source j

def packet (x y : Bool) : Port.Pipe.Packet := ⟨false,x == y,x,y⟩

def code (x y : Bool) := if x then (if y then 222 else 100) else (if y then 200 else 50)

def fuel (x y : Bool) : Port.Pipe.Stream := (code x y).testBit

def bit (e x y : Bool) := (e && x) && y

variable (u e x y : Bool)

theorem mode : Gap.Mode (board u e x y) u := by
  refine ⟨fun i l => ?_,?_⟩
  · rw [board,if_neg (by omega),if_neg (by omega)]
  rw [board,if_neg (by decide),if_pos rfl]

theorem active : Active (board u e x y) :=
  fun i => ((mode u e x y).1 _ (by omega)).trans (Gap.prepared.active i)

theorem bounded : Port.Stops (board u e x y) 38 := by
  intro j l
  unfold atDepth at l
  have b : raw e x y<2^9 := by decide +revert
  rw [board,if_pos (by omega),
    Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le b (Nat.pow_le_pow_right (by decide) (by omega)))]

theorem start : board u e x y (-56)=e := by decide +revert

theorem rawAt (i : Nat) : ray (board u e x y) 0 (-56-i)=(raw e x y).testBit i := by
  rw [ray,Rule30.run,Int.ofNat_zero,Int.sub_zero,board,if_pos (by omega),
    show ((-56:Int)-(-56-i)).toNat=i by omega]

theorem onePin (j : Int) (l : j≠ -56) :
    board u (!e) x y j=board u e x y j := by
  have q (i : Nat) (r : 0<i) :
      (raw (!e) x y).testBit i=(raw e x y).testBit i := by
    by_cases v : i<9
    · have g : ∀e x y : Bool,∀i : Fin 8,
          (raw (!e) x y).testBit (i.val+1)=(raw e x y).testBit (i.val+1) := by decide
      have h := g e x y ⟨i-1,by omega⟩
      dsimp only at h
      rwa [show i-1+1=i by omega] at h
    have b : ∀a x y : Bool,raw a x y<2^9 := by decide
    have a := Nat.pow_le_pow_right (by decide : 0<(2:Nat)) (show 9≤i by omega)
    rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (b _ _ _) a),
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (b _ _ _) a)]
  rw [board,board]
  split
  · exact q _ (by omega)
  rfl

end Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat.Live.Merge.Tower.Words.Pin.Flow.Priority.Link.Return.Depth.Trace.Launch.Input.Wait.Slot.Serial.Port.Send.Swing.Tap.Line.Dual.Feed
