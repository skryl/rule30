import Rule30.BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveMergeTowerWordsPinFlowPriorityLinkReturnDepthTraceLaunchInputWaitSlotSerialPortSendTapeZero

/-! A literal destination is toggled if and only if the
incoming enable is high and every bit of the current word
is low. Later records are still present on their own rays. -/
namespace Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat.Live.Merge.Tower.Words.Pin.Flow.Priority.Link.Return.Depth.Trace.Launch.Input.Wait.Slot.Serial.Port.Send.Tape

variable {x : Row} {i p s : Nat} {c : Bool}

theorem pipeline (rs vs : List Record) (a : Boot x i s p c (encode (rs++vs))) :
    Active x i s p (Marker.cost (encode rs).length (encode vs).length)
      (process c rs) (encode vs) := by
  have g : encode (rs++vs)=encode rs++encode vs := List.flatMap_append
  rw [g] at a
  rw [←compile]
  exact consume a

theorem beforeWrite (rs vs : List Record) (u : List Bool) (z : Bool)
    (a : Boot x i s p c (encode (rs++(u,z)::vs))) :
    Active x i s p (Marker.cost ((encode rs).length+u.length) ((encode vs).length+1))
      (process c rs && zero u) ((false,z)::encode vs) := by
  have g : encode (rs++(u,z)::vs)=(encode rs++test u)++(false,z)::encode vs := by
    simp [encode,block,List.append_assoc]
  rw [g] at a
  have r := consume a
  rw [join,compile,detect,List.length_append,testLength,List.length_cons] at r
  exact r

theorem toggle (rs vs : List Record) (u : List Bool) (z : Bool)
    (a : Boot x i s p c (encode (rs++(u,z)::vs))) :
    let t := Marker.cost ((encode rs).length+u.length) ((encode vs).length+1)
    let d := Marker.delay (Marker.width (encode vs).length)
    let q := view x i s p
    let h := target i p+2*(t+d)
    let enabled := process c rs && zero u
    q t 0=enabled ∧ x (atDepth h)=z ∧ q t (2*d)=z ∧
    q (t+d) 0=(z ^^ enabled) ∧
    (q (t+d) 0≠z ↔ process c rs=true ∧ ∀b∈u,b=false) ∧
    Marker.Ready (q (t+d)) (z ^^ enabled) (encode vs) := by
  have q := beforeWrite rs vs u z a
  have r := operands q
  obtain ⟨f,g,e⟩ := execute q
  rw [Marker.gate,Bool.not_false,Bool.and_true] at e
  rw [e] at f g
  refine ⟨q.control.1,r.2.2.2,r.2.1,g,?_,f⟩
  dsimp only
  rw [g,←exactZero]
  cases z <;> cases process c rs <;> cases zero u <;> decide

end Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat.Live.Merge.Tower.Words.Pin.Flow.Priority.Link.Return.Depth.Trace.Launch.Input.Wait.Slot.Serial.Port.Send.Tape
