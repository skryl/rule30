import Rule30.CouplerStripeSelectBankVoteEastBridgePoint

/-! A connection needs the whole earlier transmission up to
and including a site beyond the new marker, strictly before the new launch. -/
namespace Rule30.WriteChain.Select.Bank.Vote.East.Bridge
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

open Switch.Register (right Shared Cycle)
attribute [local irreducible] Switch.Register.right Carrier.ray

structure Hit (x : Row) (j : Nat) (p q : Point) (n : Nat) : Prop where
  sender : Ready x p
  receiver : Ready x q
  reached : marker q=place p n
  prior : date x j p (n+1)<q.tick

variable {x : Row} {j n i : Nat} {p q r : Point}

theorem arrived (a : Hit x j p q n) : date x j p n<q.tick :=
  Nat.lt_of_le_of_lt (monotone x j p (Nat.le_succ n)) a.prior

theorem after (a : Hit x j p q n) : p.tick<q.tick :=
  Nat.lt_trans (later x j p n) (arrived a)

theorem advance (a : Hit x j p q n) : p.slot<q.slot := by
  have := a.reached
  have := level p n
  have := atMarker q
  omega

theorem delivered (a : Hit x j p q n) (l : i≤n) : date x j p i<q.tick :=
  Nat.lt_of_le_of_lt (monotone x j p l) (arrived a)

theorem source (a : Hit x j p q n) : first p<q.tick :=
  delivered a (Nat.zero_le _)

theorem high (a : Hit x j p q n) : right x q.tick (place p n)=true := by
  rw [←a.reached]
  exact (show Visit x q.tick q.slot q.side from a.receiver).gap.mark

theorem clear (a : Hit x j p q n) (l : i<n) :
    right x q.tick (place p i)=false := by
  have y := a.reached
  have e : Depth.spot q.slot q.side=place p n := y
  have := level p i
  have := level p n
  exact (show Visit x q.tick q.slot q.side from a.receiver).gap.clear _ (by omega) (by omega)

theorem sameHit (h : Seed x j) (a : Hit x j p q n) (b : Hit x j p r i)
    (e : q.tick=r.tick) : q=r ∧ n=i := by
  have z := samePoint h a.receiver b.receiver e
  subst r
  have := a.reached
  have := b.reached
  have := level p i
  have := level p n
  exact ⟨rfl,by omega⟩

end Rule30.WriteChain.Select.Bank.Vote.East.Bridge
