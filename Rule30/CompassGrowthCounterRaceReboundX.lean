import Rule30.CompassGrowthCounterRaceReboundBits

/-!
For a positive X the lower field supplies a single independent
feedback probe and the high socket. Its moving front tests X
once per eleven ticks. The physical contact chooses release or
silence. An empty X leaves the entire Y wave untouched.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.Rebound
open Cancel.Feedback (visit finish feed send)
open Cancel.Feedback.Cascade (Ideal)
open Stop (detector)

def left (n : Nat) : Row := fun i => if i<6 then feed 0 n i else stopRow i
def seed (x y : Nat) : Row := fun i =>
  if i<12 ∧ 0<x then left (x-1) i else upper (3*y) i

theorem empty (y : Nat) : seed 0 y=upper (3*y) := by funext i;simp [seed]

theorem entry (x y : Nat) : seed x y 11=decide (0<x) := by
  cases x with
  | zero => rw [empty,upper,if_pos (by unfold head;omega)];decide
  | succ n =>
    rw [seed,if_pos (by omega),left,if_neg (by decide),stopRow,Growth.replace,if_pos rfl,
      decide_eq_true (by omega)]

theorem loaded (n y : Nat) : Ideal 0 0 n (seed (n+1) y) := by
  constructor
  · intro j l
    rw [seed,if_pos (by omega),left,if_pos l]
    rfl
  have g (j : Int) (l : 6≤j) (b : j<14) : seed (n+1) y j=stopRow j := by
    by_cases v : j<12
    · rw [seed,if_pos (by omega),left,if_neg (by omega)]
    rw [seed,if_neg (by omega),stopRow,Growth.replace,if_neg (by omega),upper]
    split
    · rfl
    have e : j=13 := by unfold head at *;omega
    rw [e,decide_eq_true (by unfold head;omega)]
    decide
  have h : Center.Reverse.word (seed (n+1) y) 6 8=176 := by
    rw [Center.words_equal (x:=seed (n+1) y) (y:=stopRow) (b:=6)
      (fun i _ => g _ (by omega) (by omega))]
    decide
  exact (by decide +kernel : ∀u : Fin 512,u.val%256=176 → (Cancel.limit (0%11)).testBit u.val=true)
    ⟨Center.Reverse.word (seed (n+1) y) 6 9,Center.Reverse.short ..⟩
    ((Center.Reverse.crop _ _ 8).trans h)

variable {n i k : Nat} {z : Row}

theorem Xsafe (a : Ideal 0 0 n z) (l : k≤visit 0 n) : ¬detector.fires (run z k) := by
  have g := a.low (k:=k) (by omega)
  rw [Stop.fires,Queue.Flare.lit,g _ (by decide),g _ (by decide),g _ (by decide),g _ (by decide)]
  exact Cancel.Feedback.darkBefore 0 n (by unfold finish;omega)

theorem Xsignal (a : Ideal 0 0 n z) (b : send (Cancel.Feedback.phase n)=true) :
    detector.fires (run z (visit 0 n+20)) ∧ ∀k<visit 0 n+20,¬detector.fires (run z k) := by
  have g := (a.contact (Nat.zero_le _)).hot b
  rw [Nat.sub_zero] at g
  refine ⟨?_,?_⟩
  · rw [run_add,Stop.fires];exact g.1
  intro k h
  by_cases l : k≤visit 0 n
  · exact Xsafe a l
  rw [show k=visit 0 n+(k-visit 0 n) by omega,run_add,Stop.fires]
  exact g.2 _ (by omega)

theorem Xsilent (a : Ideal 0 0 n z) (b : send (Cancel.Feedback.phase n)=false) :
    ¬detector.eventually z := by
  have g := a.contact (Nat.zero_le _)
  rw [Nat.sub_zero] at g
  rintro ⟨k,h⟩
  by_cases l : k≤visit 0 n
  · exact Xsafe a l h
  rw [show k=visit 0 n+(k-visit 0 n) by omega,run_add,Stop.fires] at h
  by_cases u : k-visit 0 n≤11
  · exact g.dark u h
  rw [show k-visit 0 n=11+(k-visit 0 n-11) by omega,run_add] at h
  exact (Cancel.Feedback.heldAfter (g.renew b) (by decide) _).1.quiet
    (by decide) (by unfold Cancel.color;omega) h

theorem Xbits (a : Ideal 0 0 n z) (l : i≤n) :
    let w := run z (visit 0 i)
    w 5=decide (i=n) ∧ w 4=(decide (i=n) && send (Cancel.Feedback.phase i)) := by
  dsimp only
  have h := a.low (k:=visit 0 i) (by unfold visit;omega)
  rw [h _ (by decide),h _ (by decide),Nat.zero_add]
  by_cases e : i=n
  · subst i
    have g := Cancel.Feedback.trace 0 n (t:=visit 0 n) (d:=11)
      (by decide) (by unfold finish;rfl)
    have u := g 3 (by decide)
    have w := g 4 (by decide)
    change run _ _ 5=_ at u
    change run _ _ 4=_ at w
    rw [u,w,decide_eq_true rfl]
    cases send (Cancel.Feedback.phase n) <;> decide
  rw [Cancel.Feedback.behind _ _ (by unfold Cancel.Feedback.ray visit;omega),
    Cancel.Feedback.behind _ _ (by unfold Cancel.Feedback.ray visit;omega),
    periodic,periodic,decide_eq_false e]
  rw [Queue.Flare.same (j:=108) (by unfold visit Cancel.base;omega),
    Queue.Flare.same (i:=12+39*↑(visit 0 i)+4) (j:=107) (by unfold visit Cancel.base;omega),
    Bool.false_and]
  decide

end Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.Rebound
