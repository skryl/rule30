import Rule30.CompassGrowthCounterRaceReader

/-!
Transfer from marked observations to a finite one-tick control.
This argument is independent of the counter program and its geometry.
The single required condition on a continuing observation is a bounded
positive move with no intervening hit.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.Cancel.Feedback.Cascade.Division.Reader
open Timer (travel atZero detects)

structure Reduction {Q : Type} (bound : Nat) (f : Q → Row → Q × Nat)
    (done : Q → Prop) (det : Detector) where
  Match : Q → Row → Prop
  terminal : ∀ {q z}, Match q z → done q → det.eventually z
  advance : ∀ {q z}, Match q z → ¬done q → ∃ r d, f q z=(r,d) ∧
    0<d ∧ d≤bound ∧ Match r (run z d) ∧ ∀ t<d,¬det.fires (run z t)

namespace Reduction
variable {Q : Type} {bound : Nat} {f : Q → Row → Q × Nat} {done : Q → Prop}
  {det : Detector} {q : Q} {z : Row} (a : Reduction bound f done det)

theorem sound (h : a.Match q z) (k : Nat)
    (u : Timer.signal done (travel f (atZero (bound:=bound) q) z k)) : det.eventually z := by
  induction k using Nat.strongRecOn generalizing q z with
  | ind k ih =>
    by_cases e : done q
    · exact a.terminal h e
    obtain ⟨r,d,b,l,g,m,_⟩ := a.advance h e
    by_cases t : k<d
    · by_cases p : k=0
      · rw [p,travel] at u
        exact False.elim (e u.2)
      exact False.elim (Timer.busy b g (by omega) t u)
    rw [show k=d+(k-d) by omega,Timer.add,Timer.arrive b l g] at u
    obtain ⟨i,v⟩ := ih (k-d) (by omega) m u
    exact ⟨d+i,by rw [run_add];exact v⟩

theorem complete (h : a.Match q z) (k : Nat) (u : det.fires (run z k)) :
    detects f done (atZero (bound:=bound) q) z := by
  induction k using Nat.strongRecOn generalizing q z with
  | ind k ih =>
    by_cases e : done q
    · exact ⟨0,rfl,e⟩
    obtain ⟨r,d,b,l,g,m,quiet⟩ := a.advance h e
    have l' : d≤k := Nat.le_of_not_lt (fun t => quiet k t u)
    rw [←Nat.add_sub_of_le l',run_add] at u
    obtain ⟨i,v⟩ := ih (k-d) (by omega) m u
    exact ⟨d+i,by rw [Timer.add,Timer.arrive b l g];exact v⟩

theorem correct (h : a.Match q z) :
    detects f done (atZero (bound:=bound) q) z ↔ det.eventually z := by
  constructor
  · rintro ⟨k,u⟩
    exact a.sound h k u
  rintro ⟨k,u⟩
  exact a.complete h k u

theorem warmup {d : Nat} (l : d≤bound) (h : a.Match q (run z d))
    (quiet : ∀ i<d,¬det.fires (run z i)) :
    detects f done (Timer.waiting (bound:=bound) q d) z ↔ det.eventually z := by
  rw [Timer.delay _ l,a.correct h]
  constructor
  · rintro ⟨i,v⟩
    exact ⟨d+i,by rw [run_add];exact v⟩
  rintro ⟨i,v⟩
  have g : d≤i := Nat.le_of_not_lt (fun t => quiet i t v)
  exact ⟨i-d,by rw [←run_add,Nat.add_sub_of_le g];exact v⟩

end Reduction

end Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.Cancel.Feedback.Cascade.Division.Reader
