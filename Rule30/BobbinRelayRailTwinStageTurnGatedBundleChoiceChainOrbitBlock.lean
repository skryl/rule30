import Rule30.BobbinRelayRailTwinStageTurnGatedBundleChoiceChainOrbitLock

/-! Both possible blocks have 21,796 cells. A complete incoming pulse restores the block unchanged. A fixed HOLD card and three Turn cards close the interface after four selectors. -/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice.Chain.Orbit
open RingScan Carry Shadow.Control Counter Growth
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 280000000

def slab (b : Bool) := Rec.concat (Bundle.plate b).testBit 1120
  (Rec.concat (Race.Guard.bits false).testBit 195
    (Rec.concat Choice.bits.testBit 635 (Choice.copies 4 bridge)))

theorem zero (s : Tape) : Locked 0 s := by
  intro x n k w h
  exact ⟨fun i l => False.elim (Nat.not_lt_zero i l),h⟩

theorem delayCard : Locked 2619 (Twin.word 2) :=
  locked (Stream.steadyFrom Twin.Front2.checked rfl (by decide +kernel))

theorem bridgeLock : Locked 13098 bridge := by
  have t : Locked 3493 Turn.after := locked Bundle.same
  have s : Locked 10479 (Turn.supply 3 (Rec.concat Double.stem.testBit 130 (fun _ => false))) :=
    t.many (zero _) 3
  exact delayCard.concat s

theorem slabLock (b : Bool) : Locked 21796 (slab b) := by
  have t : Locked 1687 Twin.selector := locked Stream.stable
  have a : Locked 19846 (Choice.copies 4 bridge) := t.many bridgeLock 4
  have d := (locked Choice.stable).concat a
  have g := (locked (Race.Guard.Stable.guard false)).concat d
  exact (locked (Bundle.steadyBits b)).concat g

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice.Chain.Orbit
