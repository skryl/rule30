import Rule30.BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveMergeTowerWordsPinFlowPriorityLinkReturnDepthTraceLaunchInputWaitSlotSerialPortSendSwingNorSetup

/-! Read the changed K from the next pass, and use that
same value to condition a write to B. The two-pass update
is affine in W, K and B even though each NOR is local to a
different stage of the computation. -/
namespace Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat.Live.Merge.Tower.Words.Pin.Flow.Priority.Link.Return.Depth.Trace.Launch.Input.Wait.Slot.Serial.Port.Send.Swing.Nor

def advance (a : Bits) := restart (secondStep (firstStep a))

def count (a : Bits) := a.r.toNat+2*a.w.toNat+4*(firstStep a).k.toNat

def twice (a : Bits) : Bits := ⟨false,!a.w,a.k ^^ (!a.w),a.b ^^ (a.k ^^ a.w)⟩

theorem total (a : Bits) : count (advance a)=(count a+1)%8 := by
  obtain ⟨r,w,k,b⟩ := a
  cases r <;> cases w <;> cases k <;> cases b <;> decide

theorem cycle (a : Bits) (l : a.r=false) : advance (advance a)=twice a := by
  obtain ⟨r,w,k,b⟩ := a
  change r=false at l
  subst r
  cases w <;> cases k <;> cases b <;> decide

variable {z : Row} {t s u : Nat} (h : Loaded z false)
include h

theorem update (a : NextHit z t s) : initialState z s=advance (initialState z t) := by
  obtain ⟨p,q,r⟩ := transition h a
  rw [r,q,p]
  rfl

theorem increment (a : NextHit z t s) :
    count (initialState z s)=(count (initialState z t)+1)%8 := by
  rw [update h a,total]

theorem readback (a : NextHit z t s) (b : NextHit z s u)
    (l : (initialState z t).r=false) :
    let w := initialState z t
    let k := (finalState z t).k
    k=(w.k ^^ !w.w) ∧ (initialState z s).k=k ∧
    (interim z s).k=k ∧ (finalState z t).b=w.b ∧
    (initialState z u).b=(w.b ^^ !k) ∧
    initialState z u=twice w := by
  have g := transition h a
  have f := transition h b
  have d : initialState z u=twice (initialState z t) := by
    rw [update h b,update h a,cycle _ l]
  refine ⟨?_,?_,?_,?_,?_,d⟩
  all_goals
    simp [d,f.1,g.2.2,g.2.1,g.1,firstStep,secondStep,restart,twice,l]
  all_goals cases (initialState z t).k <;> cases (initialState z t).w <;> simp

end Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat.Live.Merge.Tower.Words.Pin.Flow.Priority.Link.Return.Depth.Trace.Launch.Input.Wait.Slot.Serial.Port.Send.Swing.Nor
