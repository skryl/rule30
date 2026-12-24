import Rule30.CouplerStripeSelectBankVoteEastBridgePair

/-! All pairs before the first disagreement have
matching answer bits. At the first differing pair the resulting
one-tick XOR becomes the next source after the actual scan. -/
namespace Rule30.WriteChain.Select.Bank.Vote.East.Bridge
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

open Switch.Register (right Shared Cycle)
attribute [local irreducible] Switch.Register.right Carrier.ray

variable {x y : Row} {j n i : Nat} {p q : Point}

theorem upstream (a : Hit x j p q n) (f : Reference y x p q.tick (n+1)) (l : i≤n) :
    Shared (place p i+1) x y := by
  have s : Shared (Depth.slot p.slot+1) x y := fun u b => (f.1 u b).symm
  exact (before s j i).mp ((blankPrefix f j (by omega : i≤n+1)).mpr
    (fun _ u => clear a (by omega)))

theorem polarity (a : Hit x j p q n) (f : Reference y x p q.tick (n+1)) (l : i≤n) :
    localOr x q.tick p i=enabled x y j p i :=
  signed (upstream a f l) (f.2 _ (by omega)) (f.2 _ (by omega)) j

theorem selects (a : Hit x j p q n) (l : i≤n) :
    localOr x q.tick p i=true ↔ n≤i+1 := by
  by_cases e : i=n
  · rw [e,localOr,high a]
    simp
  rw [localOr,clear a (by omega),Bool.false_or]
  by_cases b : i+1=n
  · rw [b,high a];simp
  rw [clear a (by omega)]
  simp
  omega

theorem evaluate (a : Hit x j p q n) (f : Reference y x p q.tick (n+1))
    (l : i≤pair p q) :
    right x (q.tick+1) (place p i-2)=
      (right x q.tick (place p i-2) ^^ enabled x y j p i) ∧
    (enabled x y j p i=true ↔ n≤i+1) := by
  have v := Nat.le_trans l (lastPair a).1
  rw [←polarity a f v]
  exact ⟨nextBit ..,selects a v⟩

theorem received (h : Seed x j) (a : Hit x j p q n) :
    output x j q 0=right x (q.tick+1) (Depth.slot q.slot) := by
  have z := launch h (show Visit x q.tick q.slot q.side from a.receiver)
  have e : output x j q 0=(!right x q.tick (Depth.slot q.slot)) := z.answer
  have v := (selects a (lastPair a).1).mpr (lastPair a).2
  rw [e,←aligned a,nextBit,v]
  simp

end Rule30.WriteChain.Select.Bank.Vote.East.Bridge
