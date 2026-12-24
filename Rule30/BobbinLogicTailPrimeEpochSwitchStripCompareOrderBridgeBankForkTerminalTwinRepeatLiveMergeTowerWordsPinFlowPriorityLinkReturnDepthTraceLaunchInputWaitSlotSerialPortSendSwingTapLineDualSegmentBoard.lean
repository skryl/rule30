import Rule30.BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveMergeTowerWordsPinFlowPriorityLinkReturnDepthTraceLaunchInputWaitSlotSerialPortSendSwingTapLineDualSegmentMerge

/-! A fixed selector and two pins launch every finite instruction word on a blank exterior. -/
namespace Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat.Live.Merge.Tower.Words.Pin.Flow.Priority.Link.Return.Depth.Trace.Launch.Input.Wait.Slot.Serial.Port.Send.Swing.Tap.Line.Dual.Segment
open Port.Pipe (Packet)

def pins (u e : Bool) : Row := fun i =>
  if i= -56 then e else if i= -55 then u else Gap.source i

def board (u e : Bool) (p : Port.Pipe.Program) (m : Nat) :=
  Port.Pipe.mount (pins u e) 30 (finite p m)

variable (u e : Bool) (p : Port.Pipe.Program) (m : Nat)

theorem mode : Gap.Mode (board u e p m) u := by
  unfold Gap.Mode
  refine ⟨fun i l => ?_,?_⟩
  · rw [board,Port.Pipe.mount,if_neg (by unfold atDepth;omega),pins,
      if_neg (by omega),if_neg (by omega)]
  rw [board,Port.Pipe.mount,if_neg (by decide),pins,if_neg (by decide),if_pos rfl]

theorem active : Active (board u e p m) :=
  fun i => ((mode u e p m).1 _ (by omega)).trans (Gap.prepared.active i)

theorem bounded : Port.Stops (board u e p m) (30+32*m) := by
  intro j l
  rw [board,Port.Pipe.mount,if_pos (by unfold atDepth at *;omega)]
  exact outside _ _ _ (by unfold atDepth at *;omega)

theorem start : board u e p m (-56)=e := by
  rw [board,Port.Pipe.mount,if_neg (by decide),pins,if_pos rfl]

theorem onePin (i : Int) (l : i≠ -56) :
    board u (!e) p m i=board u e p m i := by
  simp [board,Port.Pipe.mount,pins,l]

theorem supply : Port.Pipe.tape (board u e p m) 0 30=finite p m := Port.Pipe.mounted _ _ _

theorem prepared : Holds (board u e p m) 0 30 e p m := by
  rw [Holds,supply]
  exact ⟨start u e p m,limit _ _⟩

theorem execute : Run (board u e p m) 0 30 e p m := physical (prepared _ _ _ _)

theorem localOnly {q : Port.Pipe.Program} (g : ∀i : Nat,0<i → p i=q i)
    (i : Int) (l : i< -80 ∨ -60≤i) :
    board u e p m i=board u e q m i := by
  rw [board,board,Port.Pipe.mount,Port.Pipe.mount]
  split
  · rcases l with l|l
    · exact isolated g _ _ (by unfold atDepth;omega)
    have a : 0<m ∨ m=0 := by omega
    rcases a with a|a
    · have h : ∀s : Port.Pipe.Program,Port.Pipe.head (finite s m) 0=idle :=
        fun s => (Port.Pipe.aligned (initial s a) 0 (by decide)).trans (literal _).1
      generalize c : (atDepth 30-1-i).toNat=j
      have d : j=0 ∨ j=1 ∨ j=2 ∨ j=3 := by unfold atDepth at *;omega
      have k := (h p).trans (h q).symm
      rcases d with rfl|rfl|rfl|rfl
      · exact congrArg Packet.u k
      · exact congrArg Packet.x k
      · exact congrArg Packet.y k
      exact congrArg Packet.z k
    rw [outside _ _ _ (by omega),outside _ _ _ (by omega)]
  rfl

theorem retained (b f : Bool) {q : Port.Pipe.Program} (g : ∀i : Nat,0<i → p i=q i)
    (i : Nat) (l : 2≤i) :
    Port.Pipe.memory (board u e p m) 0 30 i=Port.Pipe.memory (board b f q m) 0 30 i := by
  rw [Port.Pipe.unread,Port.Pipe.unread,supply,supply,allLater g _ _ l]

end Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat.Live.Merge.Tower.Words.Pin.Flow.Priority.Link.Return.Depth.Trace.Launch.Input.Wait.Slot.Serial.Port.Send.Swing.Tap.Line.Dual.Segment
