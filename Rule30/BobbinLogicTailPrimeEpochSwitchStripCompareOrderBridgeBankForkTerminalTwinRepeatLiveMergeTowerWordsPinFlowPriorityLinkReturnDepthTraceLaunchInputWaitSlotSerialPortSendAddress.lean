import Rule30.BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveMergeTowerWordsPinFlowPriorityLinkReturnDepthTraceLaunchInputWaitSlotSerialPortSendDeliver

/-! The same bit that decides the remote write selects
between the near address and a read at or beyond the far
target. The separation is twice the transit time. -/
namespace Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat.Live.Merge.Tower.Words.Pin.Flow.Priority.Link.Return.Depth.Trace.Launch.Input.Wait.Slot.Serial.Port.Send

variable {x : Row} {i s p n : Nat}

theorem far (h : Controller x) (a : Empty x (port i) (target i p))
    (r : ResumeAt x i (target i p+n) s) (q : choice x i s=false) :
    ∀j : Nat,0<j → j<target i p → state x i s (atDepth j)=false := by
  intro j l u
  by_cases f : port i<j
  · exact reload r a j f u
  by_cases e : j=port i
  · subst j
    exact (chosen h r (by unfold target;omega)).1.trans q
  rw [state,Input.add]
  exact cleared (returnAt h _) r.1 (rank false false i).2.2 j l
    (by change j≤rankDepth i;unfold port at f e;omega)

theorem picks (h : Controller x) (a : Empty x (port i) (target i p))
    (r : ResumeAt x i (target i p+n) s) {d : Nat} (m : Mark (state x i s) d) :
    (d=port i ↔ choice x i s=true) ∧
    (choice x i s=false → target i p≤d ∧ (d=target i p ↔ old x i p=true)) := by
  have g := (chosen h r (by unfold target;omega)).2.2
  refine ⟨⟨fun f => g.mp (f ▸ m),fun f => distinct m (g.mpr f)⟩,?_⟩
  intro q
  have b : target i p≤d := by
    by_cases l : d<target i p
    · have w := far h a r q d m.pos l
      rw [m.one] at w
      contradiction
    omega
  have e : state x i s (atDepth (target i p))=old x i p :=
    r.2 _ (by unfold atDepth;omega)
  refine ⟨b,⟨?_,?_⟩⟩
  · intro f
    subst d
    exact e.symm.trans m.one
  intro v
  by_cases l : d=target i p
  · exact l
  have t : 0<target i p := by unfold target port;omega
  rw [m.clear _ t (by omega),v] at e
  contradiction

theorem selected (h : Controller x) (f : Ends x) (a : Empty x (port i) (target i p))
    (r : ResumeAt x i (target i p+n) s) :
    ∃d : Nat,Mark (state x i s) d ∧ Seen (state x i s) (lag d) ∧
      (d=port i ↔ choice x i s=true) ∧
      (choice x i s=false → target i p≤d ∧ (d=target i p ↔ old x i p=true)) := by
  have l : 0<2^i := Nat.pow_pos (by decide)
  obtain ⟨d,m⟩ := existsMark f (show 0<s+2^i by omega)
  exact ⟨d,m,(locate (returnAt h _) m).1,picks h a r m⟩

end Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat.Live.Merge.Tower.Words.Pin.Flow.Priority.Link.Return.Depth.Trace.Launch.Input.Wait.Slot.Serial.Port.Send
