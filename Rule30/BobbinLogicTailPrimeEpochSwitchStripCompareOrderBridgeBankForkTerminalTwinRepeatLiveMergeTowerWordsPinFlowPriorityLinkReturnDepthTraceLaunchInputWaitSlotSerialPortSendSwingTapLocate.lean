import Rule30.BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveMergeTowerWordsPinFlowPriorityLinkReturnDepthTraceLaunchInputWaitSlotSerialPortSendSwingTapSensor

/-! A finite-state test sees the first departure from two
fixed expected bits. Distance is only used in the proof. -/
namespace Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat.Live.Merge.Tower.Words.Pin.Flow.Priority.Link.Return.Depth.Trace.Launch.Input.Wait.Slot.Serial.Port.Send.Swing.Tap
open Carrier (ray)

variable {z : Row} {d t : Nat}

theorem early (g : Has z d) (l : 0<t) (u : t<lag d) :
    signal z t=false := by
  have q : atDepth (22+d)+2*↑t< -48 := by unfold lag at u;unfold atDepth;omega
  rw [signal,east,west,Pin.ahead (near g) t _ (by omega),
    Pin.ahead (near g) t _ q,expected _ t l,anchor]
  simp

theorem hit (g : Has z d) :
    First z (lag d) ∧ address z (lag d)=d := by
  have p := g.pos
  have q : 0<lag d := by unfold lag;omega
  have e := marker g (lag d)
  by_cases o : d%2=1
  · have f : atDepth (22+d)+2*↑(lag d)= -47 := by unfold atDepth lag;omega
    rw [f,expected _ _ q] at e
    have a : east z (lag d)=true := by rw [east,e];cases expect z <;> decide
    exact ⟨⟨q,by rw [signal,a];rfl,fun _ l u => early g l u⟩,
      by rw [address,a];unfold lag;change 2*((d+1)/2)-1=d;omega⟩
  have f : atDepth (22+d)+2*↑(lag d)= -48 := by unfold atDepth lag;omega
  rw [f,anchor] at e
  have a : east z (lag d)=false := by
    rw [east,Pin.ahead (near g) _ _ (by omega),expected _ _ q];simp
  have b : west z (lag d)=true := by rw [west,e];cases z (-48) <;> decide
  exact ⟨⟨q,by rw [signal,b];simp,fun _ l u => early g l u⟩,
    by rw [address,a];unfold lag;change 2*((d+1)/2)-0=d;omega⟩

theorem unique {u : Nat} (a : First z t) (b : First z u) : t=u := by
  rcases Nat.lt_trichotomy t u with l|e|l
  · have q := b.2.2 t a.1 l
    rw [a.2.1] at q;contradiction
  · exact e
  have q := a.2.2 u b.1 l
  rw [b.2.1] at q;contradiction

theorem firstBit (z : Row) : east z 1=z (atDepth 23) := by
  rw [east,show 1=0+1 by rfl,Carrier.advance]
  simp only [ray,Rule30.run,Int.natCast_zero,Int.sub_zero]
  change ((z (atDepth 23) ^^ expect z) ^^ expect z)=z (atDepth 23)
  simp

theorem live (h : Active z) (n : Nat) :
    let a := regs (turn z n)
    east (turn z (n+1)) 1=sent (turn z n) ∧
    sent (turn z n)=(a.c ^^ !Nor.Mux.pick a.a) := by
  rw [firstBit]
  exact ⟨(execute h n).2.symm,(transfer (valid h n)).2⟩

end Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat.Live.Merge.Tower.Words.Pin.Flow.Priority.Link.Return.Depth.Trace.Launch.Input.Wait.Slot.Serial.Port.Send.Swing.Tap
