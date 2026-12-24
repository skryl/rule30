import Rule30.BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveMergeTowerWordsPinFlowPriorityLinkReturnDepthTraceLaunchInputWaitSlotSerialPortSendSwingNorMuxApply

/-! Two returns implement a selector on independent K
and B. A high W selects K. A low W selects B. The fourth
bit toggles exactly when the selected bit is low. -/
namespace Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat.Live.Merge.Tower.Words.Pin.Flow.Priority.Link.Return.Depth.Trace.Launch.Input.Wait.Slot.Serial.Port.Send.Swing.Nor.Mux

def pick (a : Bits) := if a.w then a.k else a.b

theorem logical (a : Bits) (l : a.r=false) :
    (guard a ^^ guard (Nor.advance a))=(!pick a) := by
  obtain ⟨r,w,k,b⟩ := a
  change r=false at l
  subst r
  cases w <;> cases k <;> cases b <;> decide

theorem emitted (z : Row) (t : Nat) : (initialState z t).r=Swing.result z t := rfl

variable {z : Row} {t s u : Nat} (h : Loaded z false)
include h

theorem selected (a : NextHit z t s) (b : NextHit z s u)
    (l : (initialState z t).r=false) :
    written z s=(old z t ^^ !pick (initialState z t)) ∧
    old z u=written z s ∧ initialState z u=Nor.twice (initialState z t) := by
  obtain ⟨p,q⟩ := write h a
  obtain ⟨g,f⟩ := write h b
  refine ⟨?_,f,?_⟩
  · rw [g,q,p,Nor.update h a,Bool.xor_assoc,logical _ l]
  rw [Nor.update h b,Nor.update h a,Nor.cycle _ l]

theorem picks (n : Nat) :
    let t := on n
    let s := off n
    let u := on (n+1)
    written z s=(old z t ^^ !pick (initialState z t)) ∧
    old z u=written z s ∧ initialState z u=Nor.twice (initialState z t) := by
  obtain ⟨a,b⟩ := pairs h n
  exact selected h a b ((emitted z _).trans (Swing.firstResult h n))

theorem toggled (n : Nat) :
    old z (on (n+1))≠old z (on n) ↔ pick (initialState z (on n))=false := by
  obtain ⟨a,b,_⟩ := picks h n
  rw [b,a]
  cases old z (on n) <;> cases pick (initialState z (on n)) <;> decide

end Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat.Live.Merge.Tower.Words.Pin.Flow.Priority.Link.Return.Depth.Trace.Launch.Input.Wait.Slot.Serial.Port.Send.Swing.Nor.Mux
