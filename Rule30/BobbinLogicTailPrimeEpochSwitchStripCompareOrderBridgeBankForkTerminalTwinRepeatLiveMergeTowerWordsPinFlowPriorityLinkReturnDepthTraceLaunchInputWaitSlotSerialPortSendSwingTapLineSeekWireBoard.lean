import Rule30.BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveMergeTowerWordsPinFlowPriorityLinkReturnDepthTraceLaunchInputWaitSlotSerialPortSendSwingTapLineSeekWireLogic

/-! One literal bit at depth eight controls an unbounded
family of independent distant inputs. All sites strictly
beyond the four data cells are arbitrary. -/
namespace Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat.Live.Merge.Tower.Words.Pin.Flow.Priority.Link.Return.Depth.Trace.Launch.Input.Wait.Slot.Serial.Port.Send.Swing.Tap.Line.Seek.Wire

def base (k : Nat) (x y : Bool) :=
  load Gap.source (distance k) x y (fun _ => ⟨false,false,false,false⟩) 0

def board (k : Nat) (e x y : Bool) (v : Port.Pipe.Stream) :=
  Port.Pipe.mount (Use.Range.setBit (base k x y) (-56) e) (start (distance k)) v

variable (k : Nat) (e x y : Bool) (v : Port.Pipe.Stream)

theorem root (j : Int) (l : atDepth (start (distance k))≤j) :
    board k e x y v j=(if j= -56 then e else base k x y j) := by
  rw [board,Port.Pipe.mount,if_neg (by omega),Use.Range.setBit]

theorem input : Span.In Gap.source 3 (board k e x y v) := by
  rw [Span.In,Gap.levelThree]
  intro i l
  rw [root _ _ _ _ _ _ (by unfold atDepth start distance at *;omega),
    if_neg (by unfold atDepth at *;omega),base,
    before _ _ _ _ _ _ _ (by unfold atDepth distance at *;omega)]

theorem active : Active (board k e x y v) :=
  fun i => (input k e x y v _ (by unfold atDepth;omega)).trans (Gap.prepared.active i)

theorem placed : Pair (board k e x y v) k e := by
  refine ⟨(input k e x y v _ (by rw [Gap.levelThree];decide)).trans Gap.prepared.one,?_,?_⟩
  · rw [root _ _ _ _ _ _ (by unfold atDepth start distance;omega),if_pos rfl]
  have h : Has (base k x y) (distance k) :=
    selected x y _ 0 Gap.prepared (by unfold distance;omega)
  refine ⟨h.pos,?_,?_⟩
  · rw [low,Use.Range.setBit,if_neg (by unfold atDepth distance;omega),
      root _ _ _ _ _ _ (by unfold atDepth start;omega),
      if_neg (by unfold atDepth distance;omega),h.one]
  intro i l u
  rw [low,Use.Range.setBit,root _ _ _ _ _ _ (by unfold atDepth start;omega),h.clear i l u]
  split <;> rfl

theorem inputs :
    let d := distance k
    payload (board k e x y v) d=x ∧ target (board k e x y v) d=y := by
  have h : payload (base k x y) (distance k)=x ∧ target (base k x y) (distance k)=y :=
    Seek.literal x y _ 0 Gap.source _
  constructor <;> dsimp only [payload,target] <;>
    rw [root _ _ _ _ _ _ (by unfold atDepth start;omega),if_neg (by unfold atDepth distance;omega)]
  · exact h.1
  exact h.2

theorem dataBit (i : Nat) :
    data (board k e x y v) (distance k) (i+1)=v i := by
  have h := congrFun (Port.Pipe.mounted (Use.Range.setBit (base k x y) (-56) e)
    (start (distance k)) v) i
  rw [Port.Pipe.tape,Use.cell,Bridge.zero] at h
  rw [data,board,←Nat.add_assoc]
  exact h

theorem onePin (i : Int) (l : i≠ -56) :
    board k (!e) x y v i=board k e x y v i := by
  simp [board,Port.Pipe.mount,Use.Range.setBit,l]

end Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat.Live.Merge.Tower.Words.Pin.Flow.Priority.Link.Return.Depth.Trace.Launch.Input.Wait.Slot.Serial.Port.Send.Swing.Tap.Line.Seek.Wire
