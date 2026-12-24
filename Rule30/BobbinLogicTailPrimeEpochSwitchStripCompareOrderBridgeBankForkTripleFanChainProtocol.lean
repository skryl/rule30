import Rule30.BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTripleFanChainFlight

/-! Ordered use of a newly written bit on successively higher
registers. Each departure follows the sender's rising write by
at most eight ticks. The receiver output acts locally and is
retained, up to corrections from lower inputs, until it becomes
the sender on the next link. -/
namespace Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Triple.Fan.Chain

def saved (n : Nat) := pivot n (resume n)

theorem recent (n : Nat) : ∃b : Nat,
    resume n≤b ∧ b<leaveAt n ∧ leaveAt n≤b+8 ∧ Fresh n b (saved n) := by
  have t : Timing n (resume n) (saved n) (leaveAt n) (arrive n) := common n
  have a := t.earlier
  have f := t.adjustment
  have l := t.settled
  have c := earlier n
  have g : ready n+4≤saved n := by unfold stable start at l;omega
  obtain ⟨b,j⟩ := fresh n _ g t.source
  have h := j.before
  have d := j.recent
  exact ⟨b,by omega,by omega,by omega,j⟩

theorem link (n : Nat) : ∃b : Nat,
    resume n≤b ∧ b<leaveAt n ∧ leaveAt n≤b+8 ∧ Fresh n b (saved n) ∧
    total (selected n (arrive n)) (count n)=true ∧
    full (n+1) (arrive n)=false ∧ full (n+1) (arrive n+1)=true ∧
    ∀r : Nat,∀c e : Bool,∀h : Nat,
      let z := word n r c e h
      state n (b+1) z=(state n b z ^^ pulse n b r) ∧
      instruction n z=(state (n+1) (arrive n) z ^^
        (bias n b (arrive n) r ^^ (selected n (arrive n) r && state n (b+1) z))) ∧
      new n z=applyMode (instruction n z) (old n z) := by
  obtain ⟨b,d,v,q,g⟩ := recent n
  have t := common n
  refine ⟨b,d,v,q,g,(interaction n _).trans t.operation,t.before,t.result,?_⟩
  intro r c e h
  have u := update n b _ r g.active (threshold n) c e h
  exact ⟨u.1,u.2,(execute _ _).1⟩

theorem handoff (n r t : Nat) (c e : Bool) (h : Nat) (l : arrive n+1≤t) :
    let z := word (n+1) r c e h
    state (n+1) t z=(instruction n z ^^ correction (n+1) (arrive n+1) t r) := by
  have a := threshold n
  exact stored _ _ _ _ _ _ _ (by omega) (by omega)

theorem continueAt (n : Nat) : ∃b : Nat,
    arrive n+5≤b ∧ Fresh (n+1) b (saved (n+1)) ∧
    ∀r : Nat,∀c e : Bool,∀h : Nat,
      let z := word (n+1) r c e h
      state (n+1) b z=(instruction n z ^^ correction (n+1) (arrive n+1) b r) ∧
      pulse (n+2) (arrive (n+1)) z=
        (bias (n+1) b (arrive (n+1)) r ^^
          (selected (n+1) (arrive (n+1)) r &&
            (instruction n z ^^ correction (n+1) (arrive n+1) (b+1) r))) := by
  obtain ⟨b,l,_,_,a⟩ := recent (n+1)
  change arrive n+5≤b at l
  refine ⟨b,l,a,?_⟩
  intro r c e h
  dsimp only
  refine ⟨handoff n r _ c e h (by omega),?_⟩
  rw [decision (n+1) b _ r a.active (threshold (n+1)) c e h,
    handoff n r (b+1) c e h (by omega)]

end Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Triple.Fan.Chain
