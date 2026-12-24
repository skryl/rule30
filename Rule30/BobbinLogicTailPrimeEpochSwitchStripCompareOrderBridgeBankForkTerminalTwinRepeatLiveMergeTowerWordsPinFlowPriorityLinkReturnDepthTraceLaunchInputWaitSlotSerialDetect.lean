import Rule30.BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveMergeTowerWordsPinFlowPriorityLinkReturnDepthTraceLaunchInputWaitSlotSerialCover

/-! A simple coincidence at the falling pair is an exact
test for a repeated maximum across the positive launches. -/
namespace Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat.Live.Merge.Tower.Words.Pin.Flow.Priority.Link.Return.Depth.Trace.Launch.Input.Wait.Slot.Serial

variable {z : Row} {s n d e : Nat}

theorem unique (a : Top z n d) (b : Top z n e) : d=e := by
  obtain ⟨i,l,v,m⟩ := a.found
  obtain ⟨j,p,q,g⟩ := b.found
  exact Nat.le_antisymm (b.largest i d l v m) (a.largest j e p q g)

theorem available (h : Controller z) (f : Ends z) (b : Top z (n-1) d)
    (m : Mark (entry z n) d) (l : 0<s) (u : s<n) : Free z s n := by
  by_cases q : Free z s n
  · exact q
  obtain ⟨e,g⟩ := existsMark f l
  have v := b.largest s e l (by omega) g
  obtain ⟨i,a,r⟩ := skipped h g u q
  have w := distinct r m
  omega

theorem detected (h : Controller z) (f : Ends z) (n : Nat) :
    Alarm z n ↔ ∃d : Nat,Top z (n-1) d ∧ Mark (entry z n) d := by
  constructor
  · rintro ⟨s,r,t,p,a,g,e⟩
    have q := a.1
    obtain ⟨d,rfl,b⟩ := top h f p
    obtain ⟨l,m⟩ := marked h f (by omega) g
    have v : d=address (entry z n) t := (same l rfl).mp e
    exact ⟨d,extend h f b (by omega) (prior a),by rw [v];exact m⟩
  rintro ⟨d,b,m⟩
  obtain ⟨i,u,v,_⟩ := b.found
  obtain ⟨s,r,l,w,p,q⟩ := cover h f (n-1) (by omega)
  obtain ⟨e,rfl,c⟩ := top h f p
  have a := unique (extend h f c w q) b
  subst e
  obtain ⟨_,x,_⟩ := launches h f l
  obtain ⟨g,t⟩ := locate (returnAt h n) m
  have y : 0<lag d := by have k := m.pos;unfold lag;omega
  exact ⟨s,_,_,p,resume x (by omega) q (available h f b m l (by omega)),g,
    (same y t).mpr rfl⟩

end Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat.Live.Merge.Tower.Words.Pin.Flow.Priority.Link.Return.Depth.Trace.Launch.Input.Wait.Slot.Serial
