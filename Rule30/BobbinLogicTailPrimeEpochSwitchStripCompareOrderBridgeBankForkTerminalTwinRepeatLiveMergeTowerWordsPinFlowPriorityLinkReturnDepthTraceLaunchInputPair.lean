import Rule30.BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveMergeTowerWordsPinFlowPriorityLinkReturnDepthTraceLaunchInputPins

/-! One of two literal loadings visits the neighbouring
candidate, the other goes farther. Both operations recur
at arbitrarily late launches for the same two rows. -/
namespace Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat.Live.Merge.Tower.Words.Pin.Flow.Priority.Link.Return.Depth.Trace.Launch.Input

theorem pair (k n : Nat) :
    let d := depth false false k
    let s := 2^(d+1)*n
    let u := s+2^k
    ∃e f : Nat,
      Seen (entry (packet d false) s) (lag d) ∧
      Seen (entry (packet d true) s) (lag d) ∧
      Mark (entry (packet d false) u) e ∧ Mark (entry (packet d true) u) f ∧
      Seen (entry (packet d false) u) (lag e) ∧ Seen (entry (packet d true) u) (lag f) ∧
      ((e=d+1 ∧ d+1<f) ∨ (f=d+1 ∧ d+1<e)) := by
  let d := depth false false k
  have l : 0<d := (rank false false k).2.2.pos
  have zero := (persists (controller l false) (mark l false) n).1
  have one := (persists (controller l true) (mark l true) n).1
  obtain ⟨_,a,_,e,r,b,c,_,p⟩ :=
    selects (controller l false) (ends l false) _ k zero
  obtain ⟨_,f,_,g,s,h,w,_,q⟩ :=
    selects (controller l true) (ends l true) _ k one
  refine ⟨e,g,a,f,b,h,c,w,?_⟩
  have v : comparison (entry (packet d false) (2^(d+1)*n)) d≠
      comparison (entry (packet d true) (2^(d+1)*n)) d := by
    rw [answer l false n,answer l true n]
    unfold Use.Range.read flip
    cases value d <;> cases decide (lag d%2=1) <;> decide
  have test : ∀a b c : Bool,a≠b → (a≠c ↔ ¬ b≠c) := by decide
  have z : (e=d+1 ↔ ¬g=d+1) :=
    p.trans ((test _ _ _ v).trans (not_congr q.symm))
  change d<e at r
  change d<g at s
  change (e=d+1 ∧ d+1<g) ∨ (g=d+1 ∧ d+1<e)
  omega

theorem arbitrary (limit : Nat) :
    ∃d k : Nat,limit<d ∧
      (∀t : Nat,Use.cell (packet d false) t (d+1)=(!Use.cell (packet d true) t (d+1))) ∧
      ∀n : Nat,
        let u := 2^(d+1)*n+2^k
        ∃e f : Nat,Mark (entry (packet d false) u) e ∧
          Mark (entry (packet d true) u) f ∧ e≠f := by
  refine ⟨_,limit,(rank false false limit).1,front _,?_⟩
  intro n
  obtain ⟨e,f,_,_,a,b,_,_,h⟩ := pair limit n
  exact ⟨e,f,a,b,by omega⟩

end Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat.Live.Merge.Tower.Words.Pin.Flow.Priority.Link.Return.Depth.Trace.Launch.Input
