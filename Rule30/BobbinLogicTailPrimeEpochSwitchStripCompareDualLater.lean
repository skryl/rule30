import Rule30.BobbinLogicTailPrimeEpochSwitchStripCompareDualRetain

/-! The unselected pin can still drive a later operation on the same
orbit. The later output is sensitive to it, with no common decoding
asserted for that later bit. -/
namespace Rule30.WriteChain.Strip.Head.Train.Compare.Timer.Launch.Age.Race.Dual

private theorem reaches {x y : Row} {t : Nat} (h : Loop.lead x y (site t-3)) :
    result x t≠result y t := by
  have g := (Loop.carry h (t+3)).1
  rw [site,show (-3:Int)-2*↑t-3+↑(t+3:Nat)= -2-↑(t+3:Nat)+2 by omega] at g
  exact g

theorem readsLeft (a b : Nat) (q : Bool) :
    result (board a b false q) (left a)≠result (board a b true q) (left a) := by
  apply reaches
  constructor
  · rw [leftData,leftData];decide
  intro i h
  unfold board input put
  simp only [if_neg (show i≠site (left a)-3 by omega)]

theorem readsRight (a b : Nat) (p : Bool) :
    result (board a b p false) (right b)≠result (board a b p true) (right b) := by
  apply reaches
  constructor
  · rw [rightData,rightData];decide
  intro i h
  unfold board input put
  simp only [if_neg (show i≠site (right b)-3 by omega)]

theorem twoReads (a b : Nat) (p : Bool) :
    let x q := if a≤b then board a b p q else board a b q p
    let m := max (left a) (right b)
    time a b<m ∧ result (x false) (time a b)=p ∧
      result (x true) (time a b)=p ∧ result (x false) m≠result (x true) m := by
  dsimp only
  by_cases h : a≤b
  · rw [if_pos h,if_pos h,(select _ _ _ _).2.2,(select _ _ _ _).2.2,
      answer,answer,if_pos h,if_pos h,Nat.max_eq_right (by unfold left right;omega)]
    exact ⟨by unfold time left right;omega,rfl,rfl,readsRight _ _ _⟩
  rw [if_neg h,if_neg h,(select _ _ _ _).2.2,(select _ _ _ _).2.2,
    answer,answer,if_neg h,if_neg h,Nat.max_eq_left (by unfold left right;omega)]
  exact ⟨by unfold time left right;omega,rfl,rfl,readsLeft _ _ _⟩

end Rule30.WriteChain.Strip.Head.Train.Compare.Timer.Launch.Age.Race.Dual
