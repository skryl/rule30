import Rule30.CompassGrowthCounterRaceChaseTravel

/-!
The slow walker has a lead of 143q ticks when the fast one
departs. They first meet at distance 65q. They take 78q further
ticks to return. Neither one is sent the value q.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.Cancel.Feedback.Cascade.Division.Store.Sum.Chase

def hunt (q t : Nat) : Pair := ⟨scout (143*q+t),courier t⟩
def home (q t : Nat) : Pair := ⟨back (65*q) t,back (65*q) t⟩
def orbit (q t : Nat) :=
  if t≤65*q then hunt q t else home q (t-65*q)

variable {q t : Nat}

theorem apart (l : t<65*q) : (hunt q t).courier.place<(hunt q t).scout.place := by
  dsimp [hunt,scout,courier,ceil16]
  omega

theorem meet (q : Nat) :
    (hunt q (65*q)).courier.place=65*q ∧ (hunt q (65*q)).scout.place=65*q := by
  dsimp [hunt,scout,courier,ceil16]
  omega

theorem closer (l : t<65*q) : next (hunt q t)=hunt q (t+1) := by
  have h := Nat.ne_of_gt (apart l)
  rw [next]
  simp only [h,false_and,if_false]
  dsimp only [hunt]
  rw [east,←Nat.add_assoc];rfl

theorem turn (q : Nat) : next (hunt q (65*q))=home q 1 := by
  have h := meet q
  have g : (hunt q (65*q)).scout.place=(hunt q (65*q)).courier.place ∧
      (hunt q (65*q)).courier.mode=.pursuing := ⟨h.2.trans h.1.symm,rfl⟩
  simp only [next,g,if_true]
  dsimp only [hunt,courier,scout]
  have e : ceil16 (143*q+65*q)=65*q := h.2
  rw [e];rfl

theorem westward (q t : Nat) : next (home q t)=home q (t+1) := by
  have h : (home q t).courier.mode≠.pursuing := by unfold home back;intro h;cases h
  rw [next]
  simp only [h,and_false,if_false]
  simp only [home,west]

theorem cycle (q t : Nat) : next (orbit q t)=orbit q (t+1) := by
  unfold orbit
  by_cases e : t<65*q
  · rw [if_pos (by omega),if_pos (by omega),closer e]
  by_cases g : t=65*q
  · subst t
    rw [if_pos (by omega),if_neg (by omega),show 65*q+1-65*q=1 by omega,turn]
  rw [if_neg (by omega),if_neg (by omega),westward,show t+1-65*q=t-65*q+1 by omega]

theorem chase (q t : Nat) : runWalk (orbit q 0) t=orbit q t := by
  induction t with
  | zero => rfl
  | succ t ih => rw [runWalk,ih,cycle]

theorem release (q : Nat) : launch (outbound (153+143*q))=orbit q 0 := by
  rw [orbit,if_pos (by omega),launch,if_pos ⟨rfl,rfl⟩,outbound,if_neg (by omega),Nat.add_sub_cancel_left]
  rfl

theorem observes (q t : Nat) : arrived (orbit q t)=decide (143*q≤t) := by
  unfold orbit
  split
  · dsimp [arrived,hunt,scout,ceil16];rw [decide_eq_decide];omega
  dsimp [arrived,home,back,floor6];rw [decide_eq_decide];omega

theorem docked (q : Nat) : clear (orbit q (143*q))=dock := by
  have h : (orbit q (143*q)).scout.place=0 := of_decide_eq_true
    ((observes q _).trans (decide_eq_true (Nat.le_refl _)))
  have g : (orbit q (143*q)).courier.place=0 := by
    unfold orbit
    split
    · dsimp [hunt,courier];omega
    dsimp [home,back,floor6];omega
  rw [clear,if_pos h,if_pos g]

theorem stride (q t d : Nat) : runWalk (orbit q t) d=orbit q (t+d) := by
  rw [←chase,←add,chase]

end Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.Cancel.Feedback.Cascade.Division.Store.Sum.Chase
