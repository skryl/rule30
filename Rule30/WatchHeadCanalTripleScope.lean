import Rule30.WatchHeadCanalTripleTap
import Rule30.WatchHeadCanalAdvance

/-! The time-180 packet responds to the input cells. Even a
middle- or last-ray change at any tick from 75 through receipt
cannot alter first arrival. Distinguish its input classification
from a detector driven by the later marked head itself. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Triple

variable (h n : Nat) (a b c : Bool)

private theorem shut : ∀ b : Bool, inspect sleeps 182 0 (fuel false b false)=true :=
  by decide +kernel

theorem locked : Locked (run (board n false b false) 182) (site n) 182 := by
  obtain ⟨q,y,e,r⟩ := inspected (shut b) (site n)
  rw [sleeps,decide_eq_true_eq] at e
  refine ⟨q.2,y%2^11,e,?_⟩
  intro i hi
  rw [board,r,upper,Nat.testBit_mod_two_pow,decide_eq_true hi,Bool.true_and]

theorem positiveLate (g : a=true ∨ c=true) {t : Nat} (l : 75≤t) (q : t≤180+129*n)
    {i : Int} (p : site n+48+↑t≤i) (v : Bool) :
    Watched.Control.First (trial (run (board n a b c) t) i v) (180+129*n-t) := by
  have e := (first n a b c g 0).2
  rw [Int.natCast_zero,Int.mul_zero,Int.sub_zero,Nat.mul_zero,Nat.add_zero] at e
  exact fires (retained e (first n a b c g n).1 q (by omega : site n+104<i) (by omega) v)

theorem negativeLate {t : Nat} (l : 75≤t) {i : Int} (p : site n+48+↑t≤i) (v : Bool) :
    ¬Watched.alarm.eventually (trial (run (board n false b false) t) i v) :=
  Canal.absent (retainedLock (locked n b) (negative n b) (by omega : site n+11<i)
    (by omega) v)

theorem immunity {t : Nat} (l : 75≤t) (q : t≤180+129*n)
    {i : Int} (p : site n+48+↑t≤i) (v : Bool) :
    Watched.alarm.eventually (trial (run (board n a b c) t) i v) ↔ a=true ∨ c=true := by
  refine ⟨?_,fun g => ⟨_,(positiveLate n a b c g l q p v).1⟩⟩
  intro e
  by_cases g : a=true ∨ c=true
  · exact g
  simp at g
  rw [g.1,g.2] at e
  exact False.elim (negativeLate n b l p v e)

theorem laterProbe (v : Bool) :
    let n := span h
    let t := 32*age h b
    let i := site n+48+↑t
    let y := run (board n false b c) t
    y i=(!c) ∧ (Watched.alarm.eventually (trial y i v) ↔ c=true) := by
  intro n t i y
  have l : 75≤t := by
    unfold t age costB
    split <;> omega
  refine ⟨(lastTap h n b c).2,?_⟩
  have e := immunity n false b c l (Nat.le_of_lt (window h b).1) (Int.le_refl i) v
  exact e.trans (by simp)

theorem middleProbe (v : Bool) :
    let n := span h
    let y := run (board n false b c) 96
    y (site n+149)=(!b) ∧
    (Watched.alarm.eventually (trial y (site n+149) v) ↔ c=true) := by
  intro n y
  refine ⟨(middleTap n b c).2,?_⟩
  have e := immunity n false b c (t:=96) (by decide) (by omega)
    (by omega : site n+48+↑(96:Nat)≤site n+149) v
  exact e.trans (by simp)

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Triple
