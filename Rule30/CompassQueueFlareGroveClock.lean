import Rule30.CompassQueueFlareGroveTrial

/-! Relate every pre-mark source command to a row of one orbit.
The initial row and detector do not receive a command clock. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Grove
open Pulse (Word)
open CTS (Program Config initial next halted)
open Focus.Path (state plus)
open Bell.Crest.Scan.Relay (tape Fault FaultAt Form FirstMark Clear scale size)
open Cut.Double (testAt deadline)

variable {d e i j k : Nat} {w v : Word}

def time (j : Nat) := 572*(j/6)+4*(j%6)+(if j%6=5 then 4 else 0)
def view (d : Nat) (w : Word) (j : Nat) := run (code.row (input d w)) (time j)
def Before (d : Nat) (w : Word) (j : Nat) :=
  ∀ i<j, Active (atStep (input d w) i)

theorem pace (j : Nat) : time j+4≤time (j+1) ∧ time (j+1)≤time j+548 := by
  unfold time;split <;> split <;> omega

theorem onTime (k : Nat) : time (stepAt k)=testAt k := by
  unfold time stepAt testAt;split <;> omega

theorem monotone {i j : Nat} (l : i≤j) : time i≤time j := by
  cases Nat.eq_or_lt_of_le l with
  | inl h => exact Nat.le_of_eq (congrArg time h)
  | inr h => unfold time;split <;> split <;> omega

theorem Before.within {r : Nat} (a : Before d w j) (p : First (input d w) r) :
    j≤r := by
  apply Nat.le_of_not_gt
  intro h
  exact (a r h).2 p.2

theorem Before.past {n : Nat} (a : Before d w j) (l : n≤j) : Before d w n :=
  fun i t => a i (by omega)

theorem Before.present (a : Before d w j) (h : w.length=2^d) :
    Active (atStep (input d w) j) ∨ target.marked (atStep (input d w) j) := by
  rcases matched h with p|⟨i,_,p,_⟩
  · exact .inl (p.1 j)
  rcases Nat.eq_or_lt_of_le (a.within p) with e|l
  · rw [e];exact .inr p.2
  exact .inl (p.1 j l)

theorem Before.next (a : Before d w j) (h : w.length=2^d)
    (m : ¬target.marked (atStep (input d w) j)) : Before d w (j+1) := by
  intro i l
  rcases Nat.eq_or_lt_of_le (show i≤j by omega) with rfl|v
  · exact (a.present h).resolve_right m
  exact a i v

theorem Before.quiet (a : Before d w j) (h : w.length=2^d)
    (t : Nat) (l : t<time j) :
    ¬Cut.panel.fires (run (code.row (input d w)) t) := by
  rcases Grove.exact h with p|⟨i,_,p,r,_⟩
  · exact fun u => p.2.1 ⟨_,u⟩
  have q := monotone (a.within p)
  rw [onTime] at q
  exact r.2 t (by omega)

theorem Before.wait (a : Before d w j) (h : w.length=2^d)
    (t : Nat) (l : t<time j+16) :
    ¬lit (run (code.row (input d w)) t) := by
  rcases Grove.exact h with p|⟨i,_,p,_,r⟩
  · exact fun u => p.2.2 ⟨_,u⟩
  have q := monotone (a.within p)
  rw [onTime] at q
  exact r.2 t (by unfold testAt at q;unfold deadline;omega)

theorem Before.visible (a : Before d w j) (h : w.length=2^d) :
    Cut.panel.fires (view d w j) ↔ target.marked (atStep (input d w) j) := by
  constructor
  · intro q
    apply Classical.byContradiction
    intro m
    have r := (pace j).1
    exact (a.next h m).quiet h _ (by omega) q
  intro m
  rcases Grove.exact h with p|⟨i,_,p,r,_⟩
  · exact False.elim ((p.1 j).2 m)
  rcases Nat.eq_or_lt_of_le (a.within p) with e|l
  · rw [view,e,onTime]
    exact r.1
  exact False.elim ((p.1 j l).2 m)

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Grove
