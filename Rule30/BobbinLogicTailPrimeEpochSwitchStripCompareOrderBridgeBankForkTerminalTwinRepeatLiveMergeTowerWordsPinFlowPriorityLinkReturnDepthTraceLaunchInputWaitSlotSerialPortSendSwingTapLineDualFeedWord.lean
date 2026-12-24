import Rule30.BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveMergeTowerWordsPinFlowPriorityLinkReturnDepthTraceLaunchInputWaitSlotSerialPortSendSwingTapLineDualFeedPhysical

/-! The complete infinite supply is a finite code for a
constant comparison packet. Four-tick samples read the
three-input product arbitrarily far outside the initial patch. -/
namespace Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat.Live.Merge.Tower.Words.Pin.Flow.Priority.Link.Return.Depth.Trace.Launch.Input.Wait.Slot.Serial.Port.Send.Swing.Tap.Line.Dual.Feed

theorem fixed (x y : Bool) : Port.Pipe.step (fuel x y)=fuel x y := by
  have g := (Port.Pipe.update (board false false x y) 6 42 0).1
  change memory (board false false x y) (0+1)=Port.Pipe.step (memory (board false false x y) 0) at g
  rw [supply,supply] at g
  exact g.symm

theorem same (x y : Bool) (i : Nat) : Port.Pipe.tail (fuel x y) i=fuel x y := by
  induction i with
  | zero => rfl
  | succ i ih => rw [Port.Pipe.tail,ih,fixed]

theorem infinite (x y : Bool) :
    Port.Pipe.compile (fun _ => packet x y)=fuel x y := by
  have g : Port.Pipe.packet (fuel x y)=(fun _ => packet x y) := by
    funext i
    rw [Port.Pipe.packet,same,first]
  rw [←g,Port.Pipe.decode]

theorem literal (z : Row) (i : Nat) :
    answer z i=Rule30.run z (6+2*i) (-62-2*↑i) := by
  rw [answer,Port.Pipe.carry,Use.cell,Bridge.site,
    show ↑(6+2*i:Nat)+atDepth (42+4*i)= -62-2*↑i by unfold atDepth;omega]

theorem repeated (u e x y : Bool) (n : Nat) :
    Rule30.run (board u e x y) (6+4*n) (-62-4*↑n)=bit e x y := by
  have g := value u e x y (2*n)
  rw [literal,even,show 2*(2*n)=4*n by omega,
    show 2*↑(2*n:Nat)=(4:Int)*↑n by omega] at g
  exact g

theorem fresh (u e x y : Bool) (n : Nat) :
    board u e x y (-62-4*↑(n+1:Nat))=false ∧
    Rule30.run (board u e x y) (6+4*(n+1)) (-62-4*↑(n+1:Nat))=bit e x y :=
  ⟨bounded _ _ _ _ _ (by unfold atDepth;omega),repeated _ _ _ _ _⟩

end Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat.Live.Merge.Tower.Words.Pin.Flow.Priority.Link.Return.Depth.Trace.Launch.Input.Wait.Slot.Serial.Port.Send.Swing.Tap.Line.Dual.Feed
