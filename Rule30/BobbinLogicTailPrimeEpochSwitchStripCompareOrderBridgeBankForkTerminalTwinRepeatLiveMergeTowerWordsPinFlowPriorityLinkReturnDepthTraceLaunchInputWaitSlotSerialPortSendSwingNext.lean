import Rule30.BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveMergeTowerWordsPinFlowPriorityLinkReturnDepthTraceLaunchInputWaitSlotSerialPortSendSwingWrite

/-! Every consecutive pair of local recognitions uses
one of the two returns. Exact timing is a conclusion. -/
namespace Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat.Live.Merge.Tower.Words.Pin.Flow.Priority.Link.Return.Depth.Trace.Launch.Input.Wait.Slot.Serial.Port.Send.Swing

structure NextHit (z : Row) (t s : Nat) : Prop where
  start : Fire z t
  finish : Fire z s
  later : t<s
  first : ∀u : Nat,t<u → u<s → ¬Fire z u

variable {z : Row} {x : Bool} {t s : Nat}

theorem pairs (h : Loaded z x) (n : Nat) :
    NextHit z (on n) (off n) ∧ NextHit z (off n) (on (n+1)) := by
  have a (k : Nat) : Fire z (on k) := (schedule h).mpr ⟨k,Or.inl rfl⟩
  have b : Fire z (off n) := (schedule h).mpr ⟨n,Or.inr rfl⟩
  refine ⟨⟨a _,b,by unfold off on instant;omega,?_⟩,
    ⟨b,a _,by unfold off on instant;omega,?_⟩⟩
  all_goals
    intro u l r g
    obtain ⟨m,e⟩ := (schedule h).mp g
    unfold on off instant at *
    omega

theorem unique {u : Nat} (a : NextHit z t s) (b : NextHit z t u) : s=u := by
  rcases Nat.lt_trichotomy s u with l|e|l
  · exact False.elim (b.first _ a.later l a.finish)
  · exact e
  exact False.elim (a.first _ b.later l b.finish)

theorem identify (h : Loaded z x) (a : NextHit z t s) :
    ∃n : Nat,(t=on n ∧ s=off n) ∨ (t=off n ∧ s=on (n+1)) := by
  obtain ⟨n,rfl|rfl⟩ := (schedule h).mp a.start
  · exact ⟨n,Or.inl ⟨rfl,unique a (pairs h n).1⟩⟩
  exact ⟨n,Or.inr ⟨rfl,unique a (pairs h n).2⟩⟩

theorem always (h : Loaded z x) (a : Fire z t) :
    ∃s : Nat,NextHit z t s := by
  obtain ⟨n,rfl|rfl⟩ := (schedule h).mp a
  · exact ⟨_,(pairs h n).1⟩
  exact ⟨_,(pairs h n).2⟩

end Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat.Live.Merge.Tower.Words.Pin.Flow.Priority.Link.Return.Depth.Trace.Launch.Input.Wait.Slot.Serial.Port.Send.Swing
