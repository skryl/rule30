import Rule30.BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveMergeTowerWordsPinFlowPriorityLinkReturnDepthTraceLaunchInputWaitSlotSerialPortPipeCode

/-! The first n logical packets and the first 4n physical
cells determine each other. No restriction is imposed on
anything beyond that interval. -/
namespace Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat.Live.Merge.Tower.Words.Pin.Flow.Priority.Link.Return.Depth.Trace.Launch.Input.Wait.Slot.Serial.Port.Pipe

def Same (v w : Stream) (n : Nat) := ∀i : Nat,i<n → v i=w i

variable {v w : Stream} {n : Nat}

theorem aligned (h : Same v w n) (i : Nat) (l : i+3<n) : head v i=head w i := by
  rw [head,head,h i (by omega),h _ (by omega),h _ (by omega),h _ (by omega)]

theorem forward (h : Same v w (n+4)) : Same (step v) (step w) n := by
  intro i l
  rw [step,step,h _ (by omega),aligned h i (by omega)]

theorem overlap (h : Same v w n) (p : Packet) (i : Nat) (l : i≤n) :
    states p v i=states p w i := by
  induction i with
  | zero => rfl
  | succ i ih => rw [states,states,ih (by omega),h _ (by omega)]

theorem back (h : Same v w n) (p : Packet) :
    Same (prepend p v) (prepend p w) (n+4) := by
  intro i l
  by_cases e : i<n
  · exact congrArg Packet.u (overlap h p i (by omega))
  have g := overlap h p n (Nat.le_refl _)
  rw [←stateAt,←stateAt] at g
  have q : i=n ∨ i=n+1 ∨ i=n+2 ∨ i=n+3 := by omega
  rcases q with rfl|rfl|rfl|rfl
  · exact congrArg Packet.u g
  · exact congrArg Packet.x g
  · exact congrArg Packet.y g
  exact congrArg Packet.z g

theorem split (n : Nat) :
    Same v w (n+4) ↔ head v 0=head w 0 ∧ Same (step v) (step w) n := by
  refine ⟨fun g => ⟨aligned g _ (by omega),forward g⟩,?_⟩
  rintro ⟨p,g⟩
  have f := back g (head v 0)
  rwa [inverse,p,inverse] at f

theorem firstStep (v : Stream) (i : Nat) : packet (step v) i=packet v (i+1) := by
  rw [Nat.add_comm,←shift]
  rfl

theorem length (n : Nat) :
    Same v w (4*n) ↔ ∀i : Nat,i<n → packet v i=packet w i := by
  induction n generalizing v w with
  | zero => exact ⟨fun _ _ l => by omega,fun _ _ l => by omega⟩
  | succ n ih =>
    rw [Nat.mul_succ,split,ih]
    constructor
    · rintro ⟨g,q⟩ i l
      cases i with
      | zero => exact g
      | succ i =>
        rw [←firstStep,←firstStep]
        exact q i (by omega)
    intro f
    refine ⟨f 0 (by omega),?_⟩
    intro i l
    rw [firstStep,firstStep,f _ (by omega)]

theorem ext (h : ∀i : Nat,packet v i=packet w i) : v=w := by
  funext i
  exact (length (v:=v) (w:=w) (i+1)).mpr (fun j _ => h j) i (by omega)

end Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat.Live.Merge.Tower.Words.Pin.Flow.Priority.Link.Return.Depth.Trace.Launch.Input.Wait.Slot.Serial.Port.Pipe
