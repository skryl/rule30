import Rule30.BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveMergeTowerWordsPinFlowPriorityLinkReturnDepthTraceLaunchInputWaitSlotSerialPortSendSwingTapRank

/-! Each generated level is read on every odd multiple
of its block length. The three lower controls have their
initial values at all these launches. -/
namespace Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat.Live.Merge.Tower.Words.Pin.Flow.Priority.Link.Return.Depth.Trace.Launch.Input.Wait.Slot.Serial.Port.Send.Swing.Tap

def index (i n : Nat) := stride i*(2*n+1)

def sample (z : Row) (i n : Nat) := turn z (index i n)

theorem startTime (i n : Nat) : period*index i n=block i*(2*n+1) := by
  rw [index,←Nat.mul_assoc];rfl

theorem epochAt (z : Row) (i n : Nat) :
    sample z i n=Depth.epoch z (block i) (2*n+1) := by
  rw [sample,turn,startTime];rfl

variable {z : Row} (h : Active z) (f : Port.Stops z 22)
include h f

theorem visit (i n : Nat) : Has (sample z i n) (depth z i) := by
  have r := record h f i
  rw [epochAt]
  refine ⟨(bound h f i).2.pos,Depth.odd r n,?_⟩
  intro j l u
  rw [Depth.matchEpoch r _ _ (by unfold atDepth;omega),f _ (by unfold atDepth;omega)]

theorem controls (i n : Nat) : Match (sample z i n) z (atDepth 23) := by
  have r := record h f i
  have p := (bound h f i).2.pos
  rw [epochAt]
  intro j l
  exact Depth.matchEpoch r _ j (by unfold atDepth at *;omega)

theorem guard (i n : Nat) :
    sample z i n (-48)=z (-48) ∧ sample z i n (-47)=z (-47) :=
  ⟨controls h f i n _ (by decide),controls h f i n _ (by decide)⟩

theorem read (i n : Nat) :
    First (sample z i n) (lag (depth z i)) ∧
    address (sample z i n) (lag (depth z i))=depth z i := hit (visit h f i n)

theorem duration (i : Nat) : lag (depth z i)≤block i := by
  have q := (bound h f i).1
  unfold lag;omega

theorem history (i n : Nat) :
    let y := turn z (index i n-1)
    let a := regs y
    (depth z i=1 ↔ a.c=Nor.Mux.pick a.a) ∧
      east (sample z i n) 1=sent y := by
  dsimp only
  have l : 0<index i n :=
    Nat.mul_pos (Nat.mul_pos (by decide) (Nat.pow_pos (by decide))) (by omega)
  have r : turn z (index i n-1+1)=sample z i n := by
    rw [Nat.sub_add_cancel l];rfl
  have g := visit h f i n
  rw [←r] at g ⊢
  exact ⟨branch h g,(live h _).1⟩

end Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat.Live.Merge.Tower.Words.Pin.Flow.Priority.Link.Return.Depth.Trace.Launch.Input.Wait.Slot.Serial.Port.Send.Swing.Tap
