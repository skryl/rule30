import Rule30.BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveMergeTowerWordsPinFlowPriorityLinkReturnDepthTraceLaunchInputWaitSlotSerialPort

/-! Admit a crossing before testing the value of the
record point. The eastern cell rules out a strictly smaller
address arriving at the same tick. -/
namespace Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat.Live.Merge.Tower.Words.Pin.Flow.Priority.Link.Return.Depth.Trace.Launch.Input.Wait.Slot.Serial.Port
open Carrier (ray)

def Meet (x : Row) (t : Nat) (r : Int) :=
  hit r t=true ∧ (∀u : Nat,u<t → watch x u=true) ∧
    (east r t=left t → ray x t (-25)=true)

variable {x : Row} {d e t : Nat}

theorem align (d : Nat) : hit (atDepth d) t=true ↔ t=lag d := by
  rw [hit,decide_eq_true_eq]
  unfold lag east atDepth left right
  omega

theorem eligible (h : Controller x) (m : Mark x e)  :
    Meet x t (atDepth d) ↔ t=lag d ∧ d≤e := by
  obtain ⟨p,q⟩ := locate h m
  have pos := m.pos
  rw [Meet,align d]
  constructor
  · rintro ⟨a,b,c⟩
    have u : t≤lag e := by
      by_cases g : t≤lag e
      · exact g
      exact False.elim (Bool.noConfusion (p.2.symm.trans (b _ (by omega))))
    refine ⟨a,?_⟩
    by_cases f : d≤e
    · exact f
    have w : t=lag e := by unfold lag at *;omega
    have j := c (by unfold east left atDepth;unfold lag at a u w;omega)
    rw [w] at j
    rw [address,j,if_pos rfl] at q
    unfold lag at *
    omega
  rintro ⟨a,b⟩
  have ql : t≤lag e := by unfold lag at *;omega
  refine ⟨a,fun i u => p.1 _ (by omega),?_⟩
  intro k
  by_cases g : t<lag e
  · have f := p.1 _ g
    rw [watch,Bool.and_eq_true] at f
    exact f.2
  have u : t=lag e := by omega
  rw [u]
  unfold east left atDepth at k
  unfold address at q
  split at q
  · assumption
  unfold lag at *
  omega

end Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat.Live.Merge.Tower.Words.Pin.Flow.Priority.Link.Return.Depth.Trace.Launch.Input.Wait.Slot.Serial.Port
