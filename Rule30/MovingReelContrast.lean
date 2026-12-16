import Rule30.MovingReelFixed

/-! The initial first letter is only one live site. For fixed
trailing letters 1101 its two settings yield opposite first-layer
outputs, opposite second-layer outputs and one versus no reports. -/
namespace Rule30.MovingReel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 3000000 in
private theorem highBit : ∀ b c : Bool,∀ i : Fin 171,
    (rail true b c).testBit i.val=
      if i.val=120 then !(rail false b c).testBit i.val else (rail false b c).testBit i.val := by
  decide +kernel

theorem finiteSeed.changeA (b c d e : Bool) (n : Nat) (i : Int) :
    finiteSeed true b c d e n i=
      if i=6 then !finiteSeed false b c d e n i else finiteSeed false b c d e n i := by
  unfold finiteSeed seedRow layout
  by_cases l : i< -114
  · rw [if_pos l,if_neg (by omega : i≠6),if_pos l]
  by_cases u : i<57
  · simp only [if_neg l,if_pos u]
    have a := highBit b c ⟨(i+114).toNat,by omega⟩
    simpa only [show (i+114).toNat=120 ↔ i=6 by omega] using a
  simp [l,u,show i≠6 by omega]

def exampleSeed (a : Bool) (n : Nat) := finiteSeed a true true false true n

theorem exampleSeed.values (a : Bool) (n : Nat) :
    let x := exampleSeed a n
    x 6=a ∧ run x 11 (-1)=(!a) ∧ run x 103081 (-47570)=a ∧ run x 103095 (-47578)=a := by
  have h : Linked (exampleSeed a n)
      (priming true true false true (assemble (delay n) 0 (cutoff n))) a true true :=
    linked _ _ _ _
  obtain ⟨_,_,p,q⟩ := finiteSeed.pin a true true false true n
  have b := h.word 120 (by decide)
  dsimp only
  refine ⟨?_,h.first.trans ?_,?_,?_⟩
  · exact b.symm.trans (by cases a <;> decide)
  · cases a <;> decide
  · exact p.trans (by cases a <;> decide)
  exact q.trans (by cases a <;> decide)

theorem exampleSeed.signal (a : Bool) (n t : Nat) :
    reports (exampleSeed a n) t ↔ t=startMark n ∧ a=false := by
  rw [exampleSeed,finiteSeed.alarm]
  cases a <;> rfl

theorem exampleSeed.pair (n : Nat) :
    (∀ i : Int, i≠6 → exampleSeed false n i=exampleSeed true n i) ∧
    (∀ t,reports (exampleSeed false n) t ↔ t=startMark n) ∧
    (∀ t,¬reports (exampleSeed true n) t) := by
  constructor
  · intro i l
    rw [exampleSeed,exampleSeed,finiteSeed.changeA,if_neg l]
  simp only [exampleSeed.signal,and_true,Bool.true_eq_false,and_false,not_false_eq_true,
    implies_true,true_and,iff_self]

end Rule30.MovingReel
