import Rule30.BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveMergeTowerWordsPinFlowPriorityLinkReturnDepthTraceLaunchInputWaitSlotSerialPortSendTravel

/-! The same rank can be read on an infinite sequence of
launches just before a full prefix return. Timing depends
on the width but on none of the data bits. -/
namespace Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat.Live.Merge.Tower.Words.Pin.Flow.Priority.Link.Return.Depth.Trace.Launch.Input.Wait.Slot.Serial.Port.Send

def port (i : Nat) := rankDepth i+1

def start (i w j : Nat) := 2^i*(2*(2^w*(j+1)-1)+1)

def ResumeAt (x : Row) (i w s : Nat) :=
  Mark (entry x s) (rankDepth i) ∧ Orbit.Prefix (entry x (s+2^i)) x w

variable {x : Row} {i w s : Nat}

theorem landing (i w j : Nat) :
    start i w j+2^i=2^w*(2^i*(2*(j+1))) := by
  have g : 0<2^w*(j+1) := Nat.mul_pos (Nat.pow_pos (by decide)) (by omega)
  rw [start,← Nat.mul_succ,Nat.succ_eq_add_one,show 2*(2^w*(j+1)-1)+1+1=2*(2^w*(j+1)) by omega]
  ac_rfl

theorem late (i w j : Nat) : j<start i w j := by
  have f := Orbit.bound (j+1) w
  have g := Orbit.bound (2*(2^w*(j+1)-1)+1) i
  unfold start;omega

theorem rankAt (h : Controller x) (a : Clear x (rankDepth i)) (j : Nat) :
    Mark (entry x (2^i*(2*j+1))) (rankDepth i) := by
  have g := Orbit.carry (d:=rankDepth i) ((Wait.base h).mp a) (2^i*(2*j+1))
  have m : Mark (entry seed (2^i*(2*j+1))) (rankDepth i) := atOdd i j
  exact ⟨m.pos,(g _ (by unfold atDepth;omega)).trans m.one,fun j u v =>
    (g _ (by unfold atDepth;omega)).trans (m.clear j u v)⟩

theorem recurring (h : Controller x) (a : Clear x (rankDepth i)) (w j : Nat) :
    ResumeAt x i w (start i w j) := by
  refine ⟨rankAt h a _,?_⟩
  rw [landing]
  exact Orbit.back h _ _

def choice (x : Row) (i s : Nat) :=
  comparison (entry x s) (rankDepth i) ^^ polarity (period i) (rankDepth i)

theorem chosen (h : Controller x) (p : ResumeAt x i w s) (l : port i≤w) :
    entry x (s+2^i) (atDepth (port i))=choice x i s ∧
    x (atDepth (port i))=choice x i s ∧
    (Mark (entry x (s+2^i)) (port i) ↔ choice x i s=true) := by
  have g : entry x (s+2^i) (atDepth (port i))=choice x i s := by
    rw [Input.add]
    exact transfer (returnAt h s) p.1 (rank false false i).2.2
  have v := p.2 (atDepth (port i)) (by unfold atDepth;omega)
  refine ⟨g,v.symm.trans g,?_⟩
  rw [← g,Input.add]
  exact ⟨fun m => m.one,fun u =>
    ⟨by unfold port;omega,u,fun j a b =>
      cleared (returnAt h s) p.1 (rank false false i).2.2 j a
        (by change j≤rankDepth i;unfold port at b;omega)⟩⟩

end Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat.Live.Merge.Tower.Words.Pin.Flow.Priority.Link.Return.Depth.Trace.Launch.Input.Wait.Slot.Serial.Port.Send
