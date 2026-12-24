import Rule30.BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveMergeTowerWordsPinFlowPriorityLinkReturnDepthTraceLaunchInputWaitSlotSerialPortSendTapeRead

/-! A station consumes its previously loaded pair, writes
through the destination and emits the next control word. -/
namespace Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat.Live.Merge.Tower.Words.Pin.Flow.Priority.Link.Return.Depth.Trace.Launch.Input.Wait.Slot.Serial.Port.Send.Tape
open Marker (Op)

variable {x : Row} {i p s t : Nat} {c a b : Bool} {ys : List Op}

theorem operands (q : Active x i s p t c ((a,b)::ys)) :
    let d := Marker.delay (Marker.width ys.length)
    view x i s p t (2*d-1)=a ∧ view x i s p t (2*d)=b ∧
    x (atDepth (target i p+2*(t+d)-1))=a ∧ x (atDepth (target i p+2*(t+d)))=b := by
  let d := Marker.delay (Marker.width ys.length)
  have g : 4≤d := Marker.delayMin _
  have l := Marker.room ys.length
  have u : 2*d<Marker.width ((a,b)::ys).length := by
    rw [List.length_cons,Marker.width];unfold d;omega
  have f : 2*d-1<Marker.width ((a,b)::ys).length := by omega
  have e := (Marker.literals d g c a b (Marker.prepare false ys)).2
  have y : view x i s p t (2*d)=b := (q.suffix _ u).trans e.2
  have z : view x i s p t (2*d-1)=a := (q.suffix _ f).trans e.1
  refine ⟨z,y,?_,?_⟩
  · rw [show target i p+2*(t+d)-1=target i p+(2*t+(2*d-1)) by omega]
    exact (q.unread _ (by omega) f).symm.trans z
  rw [show target i p+2*(t+d)=target i p+(2*t+2*d) by omega]
  exact (q.unread _ (by omega) u).symm.trans y

theorem execute (q : Active x i s p t c ((a,b)::ys)) :
    let d := Marker.delay (Marker.width ys.length)
    let u := view x i s p t
    let v := u (2*d) ^^ (u 0 && !u (2*d-1))
    Marker.Ready (view x i s p (t+d)) v ys ∧
    view x i s p (t+d) 0=v ∧ v=Marker.gate c a b := by
  have h : Marker.Ready (view x i s p (t+Marker.delay (Marker.width ys.length)))
      (Marker.gate c a b) ys := by
    unfold view
    rw [motion,Marker.plus,←motion]
    exact q.suffix.move
  dsimp only
  rw [(operands q).1,(operands q).2.1,q.control.1]
  exact ⟨h,h.mark.1,rfl⟩

end Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat.Live.Merge.Tower.Words.Pin.Flow.Priority.Link.Return.Depth.Trace.Launch.Input.Wait.Slot.Serial.Port.Send.Tape
