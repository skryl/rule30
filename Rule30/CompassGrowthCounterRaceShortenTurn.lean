import Rule30.CompassGrowthCounterRaceShortenDebit

/-!
At the chosen instant the longer run and the new run have
the same station state and head position. One ordinary
Rule 30 bit changes under the head. Both the later Y zero
and the new X-zero decision follow from that change.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.Cancel.Feedback.Cascade.Division.Store.Sum.Solo.Shorten
variable {p n k y : Nat} {z : Row}

def prior (n : Nat) := 112+130*n

theorem Covers.crossing (a : Covers p k z) (h : small n≤k) :
    travel (Solo.initial p) z (moment p (small n))=
      pending (.down (phase 9)) 0 1 (scan (distance (small n))) := by
  have f : 13≤k := by unfold small at h;omega
  have b : prior n<k := by unfold small at h;unfold prior;omega
  have u := a.down f (Nat.le_of_lt b)
  have g := a.order (Nat.le_of_lt b)
  rw [if_neg (Nat.ne_of_lt b),if_neg (by unfold prior;omega),
    show phase (prior n+1)=phase 9 by apply Fin.ext;dsimp [phase,prior];omega] at g
  have t : visit p (2+prior n)+10=moment p (small n) := by
    unfold moment sampleTime visit prior distance small;omega
  have v := a.follows f (t:=visit p (2+prior n)) (d:=10) (q:=.none)
    (by unfold valid launch visit prior;rw [if_neg (by omega),if_neg (by omega)];decide)
  have l : position p k (moment p (small n))=scan (distance (small n)) := by
    rw [position,if_neg (by unfold moment sampleTime launch distance small;omega),
      show moment p (small n)-launch p 2=Solo.crossing (small n) by
        unfold moment sampleTime launch Solo.crossing distance small;omega,flight,
      if_pos (by unfold Solo.crossing distance;omega),whereAt (by unfold small;omega),scan]
  rw [←t,advanceTime,u,depart g (by decide) (by change 10≤11;decide)]
  rw [t,l] at v
  simp only [Chase.go,v]

theorem cold (n : Nat) : hit (phase (small n))=false := by
  rw [show phase (small n)=phase 6 by apply Fin.ext;dsimp [small,phase];omega]
  decide +kernel

theorem unchanged (p : Nat) (h : small n<y) :
    travel (Solo.initial p) (single p y n) (moment p (small n))=
      travel (Solo.initial p) (row p y) (moment p (small n)) := by
  have a : Covers p y (row p y) := fun _ _ _ => rfl
  rw [(both p h).1.crossing (Nat.le_refl _),a.crossing (Nat.le_of_lt h)]

theorem right (p : Nat) (h : small n<y) :
    let k := small n
    let t := moment p k
    let w := run (row p y) t
    run (single p y n) t=Growth.replace w (location k) (!(w (location k))) := by
  have g : 13≤small n := by unfold small;omega
  have f := seen (Sum.start p y) (d:=distance (small n)) (by unfold distance;omega)
  rw [decide_eq_false (by unfold distance;omega),changed] at f
  have ff := (by decide : ∀ a b : Bool,(a ^^ b)=false → a=b) _ _ f
  dsimp only
  rw [(restored p y n).1]
  change overwrite (run (row p y) (moment p (small n))) (distance (small n))=
    Growth.replace _ _ _
  unfold overwrite location moment row
  rw [ff]

theorem oneCell (p : Nat) (h : small n<y) :
    let k := small n
    let t := moment p k
    let w := run (row p y) t
    Trace p k (single p y n) ∧
    travel (Solo.initial p) (single p y n) t=travel (Solo.initial p) (row p y) t ∧
    (travel (Solo.initial p) (row p y) t).head=scan (distance k) ∧
    run (single p y n) t=Growth.replace w (location k) (!(w (location k))) := by
  have a : Covers p y (row p y) := fun _ _ _ => rfl
  refine ⟨(both p h).1.trace (by unfold small;omega) (cold n),unchanged p h,?_,right p h⟩
  rw [a.crossing (Nat.le_of_lt h)];rfl

end Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.Cancel.Feedback.Cascade.Division.Store.Sum.Solo.Shorten
