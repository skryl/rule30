import Rule30.CouplerStripeSelectBankVoteEastBridgeInput

/-! Every finite trial at the last pair preserves the
sender and its earlier handoffs. The two computed bits select the
new address or skip it for a strictly deeper one. -/
namespace Rule30.WriteChain.Select.Bank.Vote.East.Bridge
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

open Switch.Register (right Shared Cycle)
attribute [local irreducible] Switch.Register.right Carrier.ray

variable {x y z : Row} {j n d u : Nat} {p q : Point} {b : Bool}

def stage (q : Point) := q.slot-1

theorem matchStage (a : Hit x j p q n) :
    place p (pair p q)=Depth.slot (stage q) ∧ stage q+1=q.slot := by
  have e := advance a
  have v := aligned a
  unfold stage
  unfold Depth.slot at *
  omega

theorem again (h : Seed x j) (a : Hit x j p q n) (f : Patch x y p.slot d) :
    ∃u b,Link y q.tick u b := by
  have m : Visit x p.tick p.slot p.side := a.sender
  have v : Visit x q.tick q.slot q.side := a.receiver
  have l := m.size
  have g := Flow.outside f
  have w : Frame (right y q.tick) := fun i e w =>
    (g.after _ i (by unfold Depth.slot;omega)).trans (frame h v.tick i e w)
  obtain ⟨r,b,v,z⟩ := Pivot.deep (patchEdge h f)
    ((g _ (by unfold Depth.slot;omega)).trans (edge h).1) v.tick.1
    (fun i l u => (w i l (by omega)).trans (Depth.origin _ _ u))
  exact ⟨r,b,linked (scan w v z)⟩

theorem testPair (a : Hit x j p q n) (y : Row) :
    localOr y q.tick p (pair p q)=Rise.test y q.tick (stage q) := by
  rw [localOr,show place p (pair p q+1)=place p (pair p q)-1 from Flow.nextSite _ _,
    (matchStage a).1]
  rfl

theorem chooses (a : Hit x j p q n) (g : Flow.Patch y x (place p (pair p q)) d)
    (v : Link y q.tick u b) :
    q.slot≤u ∧ (u=q.slot ↔ localOr y q.tick p (pair p q)=true) := by
  obtain ⟨e,l⟩ := matchStage a
  rw [e] at g
  have m : Visit x q.tick q.slot q.side := a.receiver
  obtain ⟨w,z⟩ := candidate m (by omega : stage q<q.slot) g v
  rw [l] at z
  rw [testPair a]
  exact ⟨by omega,z⟩

theorem signedTrial (a : Hit x j p q n) (f : Reference z x p q.tick (n+1))
    (g : Flow.Patch y x (place p (pair p q)) d) :
    localOr y q.tick p (pair p q)=enabled y z j p (pair p q) := by
  have l := (lastPair a).1
  have e := upstream a f l
  exact signed (fun i v => (Flow.outside g i v).trans (e i v))
    (f.2 _ (by omega)) (f.2 _ (by omega)) j

end Rule30.WriteChain.Select.Bank.Vote.East.Bridge
