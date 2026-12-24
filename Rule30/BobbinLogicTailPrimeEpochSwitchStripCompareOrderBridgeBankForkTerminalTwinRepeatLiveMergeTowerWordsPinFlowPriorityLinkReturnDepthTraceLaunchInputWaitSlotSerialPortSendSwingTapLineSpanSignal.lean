import Rule30.BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveMergeTowerWordsPinFlowPriorityLinkReturnDepthTraceLaunchInputWaitSlotSerialPortSendSwingTapLineSpan

/-! The bit sampled at the earlier marker crossing returns
at the later arrival with one fixed polarity. It alternates
on a single history, regardless of all downstream data. -/
namespace Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat.Live.Merge.Tower.Words.Pin.Flow.Priority.Link.Return.Depth.Trace.Launch.Input.Wait.Slot.Serial.Port.Send.Swing.Tap.Line.Span

variable {z a : Row} {i k j : Nat} (h : Seed z)
include h

theorem repeated (f : In z j a) (n : Nat) :
    Match (Depth.epoch a (block j) n) z (atDepth (22+depth z j)) :=
  fun u l => (carried f (block j*n) u l).trans
    (Depth.matchEpoch (record h.active h.blank j) n _ l)

theorem coherent (f : In z (stage i k) a) (n : Nat) :
    Match (emit a i k n) (emit z i k 0) (atDepth (22+depth z (stage i k))) := by
  rw [emit,emit,epochAt,epochAt,Depth.epoch,Depth.epoch,firstTime i k n,←Bridge.add]
  exact carried (repeated h f n) _

theorem actual (f : In z j a) (n : Nat) :
    bit (receive a j n) (depth z j)=(bit a (depth z j) ^^ decide (n%2=0)) := by
  have r := record h.active h.blank j
  have p := (bound h.active h.blank j).2.pos
  have l : z (atDepth (22+depth z j))=false := h.blank _ (by unfold atDepth;omega)
  rw [bit,bit,receive,Depth.epoch,edge f,l,Bool.xor_false]
  by_cases q : n%2=0
  · rw [decide_eq_true q,show n+1=2*(n/2)+1 by omega]
    have g := Depth.odd r (n/2)
    rw [Depth.epoch] at g
    rw [g,Bool.xor_comm]
  rw [decide_eq_false q,show n+1=2*(n/2+1) by omega]
  have g := Depth.even r (n/2+1) (atDepth (22+depth z j)) (by omega)
  rw [Depth.epoch] at g
  rw [g,l,Bool.xor_comm]

theorem transmit (f : In z (stage i k) a) (n : Nat) :
    bit (receive a (stage i k) n) (depth z (stage i k))=
      (signal z a i k n ^^ polarity z i k) := by
  have g := tracking (coherent h f n) (block i) (lag (depth z i)+1)
  have c : bit (receive z (stage i k) 0) (depth z (stage i k))=true :=
    Depth.odd (record h.active h.blank (stage i k)) 0
  have v : Bridge.east (emit z i k 0) (block i) (atDepth (22+depth z (stage i k)))=true := by
    rw [←link] at c
    exact c
  rw [v,Bool.xor_true] at g
  rw [←link]
  exact g

theorem alternate (f : In z (stage i k) a) (n : Nat) :
    signal z a i k (n+1)=(!signal z a i k n) := by
  have g := (transmit h f n).symm.trans (actual h f n)
  have q := (transmit h f (n+1)).symm.trans (actual h f (n+1))
  rw [show decide ((n+1)%2=0)=(!decide (n%2=0)) by
    by_cases e : n%2=0
    · rw [decide_eq_true e,decide_eq_false (by omega)];rfl
    rw [decide_eq_false e,decide_eq_true (by omega)];rfl] at q
  exact (show ∀x y z p v : Bool,(x ^^ p)=(z ^^ v) → (y ^^ p)=(z ^^ !v) → y=(!x)
    by decide) _ _ _ _ _ g q

end Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat.Live.Merge.Tower.Words.Pin.Flow.Priority.Link.Return.Depth.Trace.Launch.Input.Wait.Slot.Serial.Port.Send.Swing.Tap.Line.Span
