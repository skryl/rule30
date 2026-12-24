import Rule30.BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveMergeTowerWordsPinFlowPriorityLinkReturnDepthTraceLaunchInputWaitSlotSerialPortSendSwingTapLineSpanSweepPeriod

/-! The earlier physical signal chooses between two full
reversible sweeps, with every remaining packet accounted for.
At depth eight this signal is the depth-six XOR answer. -/
namespace Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat.Live.Merge.Tower.Words.Pin.Flow.Priority.Link.Return.Depth.Trace.Launch.Input.Wait.Slot.Serial.Port.Send.Swing.Tap.Line.Span.Sweep

variable {z a : Row} {i k count : Nat}

theorem act (h : Seed z) (f : In z (stage i k) a) (n : Nat)
    (l : 4*count<depth z (stage i k)) :
    let j := stage i k
    let y := receive a j n
    let e := signal z a i k n ^^ polarity z i k
    Port.Pipe.word y (2*count) (left z j)=Port.Pipe.rounds e (word z y j) count := by
  dsimp only
  rw [←transmit h f,early h f n l]

theorem bursts (h : Seed z) (i count : Nat) :
    let k := 4*count
    let j := stage i k
    ∀a : Row,In z j a → ∀n : Nat,
      let y := receive a j n
      let e := signal z a i k n ^^ polarity z i k
      Port.Pipe.word y (2*count) (left z j)=Port.Pipe.rounds e (word z y j) count := by
  have g := farther h i (4*count)
  exact fun _ f n => act h (count:=count) f n (by omega)

theorem meter (h : Seed z) (f : In z (stage i k) a) (n : Nat)
    (l : 4*count<depth z (stage i k))
    (g : Port.Pipe.Valid (word z (receive a (stage i k) n) (stage i k))) :
    let j := stage i k
    let y := receive a j n
    let e := signal z a i k n ^^ polarity z i k
    let p := Port.Pipe.word y (2*count) (left z j)
    Port.Pipe.Valid p ∧ Port.Pipe.count (p 0)=
      (Port.Pipe.count (word z y j 0)+count*e.toNat)%4 := by
  dsimp only
  rw [act h f n l]
  exact Port.Pipe.value g _ _

theorem direct (f : In Gap.source 3 a) (n : Nat) :
    let b := sample a 2 n
    let y := receive a 3 n
    let e := written b 6
    Has b 6 ∧ e=(target b 6 ^^ payload b 6) ∧ bit y 8=e ∧
      Port.Pipe.word y 2 27=Port.Pipe.sweep (Port.Pipe.inlet e) (Port.Pipe.word y 0 27) ∧
      written (sample a 2 (n+1)) 6=(!e) := by
  have g := Span.output f n
  have q := early (count:=1) Gap.prepared f n (by rw [Gap.levelThree];decide)
  rw [word,left,Gap.levelThree,g.2.2.1] at q
  exact ⟨g.1,g.2.1,g.2.2.1,q,g.2.2.2⟩

end Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat.Live.Merge.Tower.Words.Pin.Flow.Priority.Link.Return.Depth.Trace.Launch.Input.Wait.Slot.Serial.Port.Send.Swing.Tap.Line.Span.Sweep
