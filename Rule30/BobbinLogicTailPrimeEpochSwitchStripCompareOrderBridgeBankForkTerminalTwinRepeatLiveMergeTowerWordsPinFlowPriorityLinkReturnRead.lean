import Rule30.BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveMergeTowerWordsPinFlowPriorityLinkReturnGate

/-! The restored record markers reach the same three physical
receiver circuits as before. The output of the last NOR-controlled
write is the payload of the fourth record for the next round. -/
namespace Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat.Live.Merge.Tower.Words.Pin.Flow.Priority.Link.Return
open Carrier (ray)

theorem layout : ∀a b c : Bool,
    let u := code a b c
    u.testBit 0=c ∧ u.testBit 1=true ∧
    (∀i : Fin 6,u.testBit (i.val+2)=false) ∧
    (∀i : Fin 18,u.testBit (i.val+8)=model b a true i.val) := by decide +kernel

theorem leaders : ∀a b c : Bool,
    let u := code a b c
    (travel u 1).testBit 24=false ∧
    (travel u 5).testBit 16=a ∧
    (travel u 9).testBit 8=(a == b) := by decide +kernel

variable {x : Row} {a b c : Bool}

theorem mounted (h : Ready x a b c) :
    Installed (station x 2) b a true := by
  intro i l r
  have e := (layout a b c).2.2.2 ⟨i.toNat,by omega⟩
  dsimp only at e
  rw [← h (i.toNat+8),Int.toNat_of_nonneg l] at e
  rw [station,Order.shift,show upper 2-1+i= -26+↑(i.toNat+8:Nat) by unfold upper;omega]
  exact e

theorem pair (h : Ready x a b c) :
    Pair (station x 2) 1 b c := by
  obtain ⟨d,m,p,_⟩ := layout a b c
  rw [← h 0] at d
  rw [← h 1] at m
  refine ⟨by decide,?_,?_,m,d,?_⟩
  · rw [mounted h _ (by decide) (by decide)]
    cases b <;> cases a <;> decide +kernel
  · rw [mounted h _ (by decide) (by decide)]
    cases b <;> cases a <;> decide +kernel
  intro i l r
  unfold mark at l
  have e := p ⟨(6+i).toNat,by omega⟩
  dsimp only at e
  rw [← h ((6+i).toNat+2)] at e
  rw [station,Order.shift,show upper 2-1+i= -26+↑((6+i).toNat+2:Nat) by unfold upper;omega]
  exact e

theorem inputs (h : Ready x a b c) :
    ray x 5 (-16)=(b == c) ∧ ray x 9 (-8)=(b == c) ∧
    ray x 13 0=next a b c := by
  obtain ⟨p,q,r⟩ := outcomes (pair h) (mounted h)
  rw [move] at p q r
  exact ⟨p,q,r⟩

theorem series (h : Ready x a b c) :
    ray x 1 0=false ∧ ray x 5 0=a ∧ ray x 9 0=(a == b) ∧
    ray x 13 0=next a b c := by
  obtain ⟨p,q,r⟩ := leaders a b c
  rw [← flow h 1 24] at p
  rw [← flow h 5 16] at q
  rw [← flow h 9 8] at r
  exact ⟨p,q,r,(inputs h).2.2⟩

end Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat.Live.Merge.Tower.Words.Pin.Flow.Priority.Link.Return
