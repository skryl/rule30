import Rule30.CompassGrowthCounterRaceChaseStep

/-!
If either system announces a stop then the first station
announcement precedes the first detector hit by exactly
8, 22 or 33 ticks. There is no deadline parameter.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.Cancel.Feedback.Cascade.Division.Store.Sum.Chase
open Stop (detector)

variable {p : Nat} {c : State p} {w w' : Watch p} {z : Row}
  {a : Pair} {e : Spare} {k d : Nat}

def event (w : Watch p) (z : Row) (k : Nat) :=
  signal (travel w z k) ∨ detector.fires (run z k)

def FirstStop (w : Watch p) (z : Row) (t : Nat) :=
  signal (travel w z t) ∧ ∀ i<t,¬signal (travel w z i)

def Aligned (w : Watch p) (z : Row) :=
  ∃ t n,FirstStop w z t ∧ Offset n ∧ First z (t+n)

theorem Aligned.lift (h : Aligned w' (run z d)) (f : travel w z d=w')
    (g : ∀ i<d,¬event w z i) : Aligned w z := by
  subst w'
  obtain ⟨t,n,⟨r,s⟩,b,⟨u,v⟩⟩ := h
  refine ⟨d+t,n,⟨by rw [plus];exact r,?_⟩,b,⟨by rw [Nat.add_assoc,run_add];exact u,?_⟩⟩
  · intro i l x
    by_cases a : i<d
    · exact g i a (.inl x)
    rw [show i=d+(i-d) by omega,plus] at x
    exact s _ (by omega) x
  intro i l x
  by_cases a : i<d
  · exact g i a (.inr x)
  rw [show i=d+(i-d) by omega,run_add] at x
  exact v _ (by omega) x

theorem At.aligned (u : At p c a e z) (b : event (mark c.pc e a) z k) :
    Aligned (mark c.pc e a) z := by
  induction k using Nat.strongRecOn generalizing c a e z with
  | ind k ih =>
    rcases u.classify with ⟨f,n,g,h⟩|⟨f,s⟩|⟨f,_⟩
    · exact ⟨0,n,⟨⟨rfl,f⟩,fun _ q => False.elim (Nat.not_lt_zero _ q)⟩,
        g,by rw [Nat.zero_add];exact h⟩
    · rw [f] at b
      exact False.elim (b.elim (asleep p a e z k) (s k))
    obtain ⟨d,a',e',l,_,r,s,m⟩ := u.instruction f
    have g : ∀ i<d,¬event (mark c.pc e a) z i := by
      intro i q x
      exact x.elim (m i q).2.1 (m i q).2.2
    have t : d≤k := Nat.le_of_not_lt (fun j => g k j b)
    rw [event,←Nat.add_sub_of_le t,plus,r,run_add] at b
    exact (ih (k-d) (by omega) s b).lift r g

def initial (p : Nat) : Watch p := pending (.check (idx p 0)) 0 289 dock

theorem firstMark (p x y : Nat) :
    travel (initial p) (board p x (plan y)) 289=mark (test p 0 x y).pc 0 dock := by
  rw [initial,pause _ _ _ _ (by decide) (Nat.le_refl _),quiet];rfl

theorem agreement (p x y : Nat) (b : event (initial p) (board p x (plan y)) k) :
    Aligned (initial p) (board p x (plan y)) := by
  have g : ∀ i<289,¬event (initial p) (board p x (plan y)) i := by
    intro i l t
    rcases t with f|f
    · rw [initial,pause _ _ _ _ (by decide) (by omega),signal,pending] at f
      dsimp only at f;omega
    exact Cascade.safe _ (Nat.zero_le p) (Nat.zero_le x) (by change i≤289;omega) f
  have t : 289≤k := Nat.le_of_not_lt (fun j => g k j b)
  rw [event,←Nat.add_sub_of_le t,plus,firstMark,run_add] at b
  have u : At p (test p 0 x y) dock 0 (run (board p x (plan y)) 289) :=
    .check x y 0 (Nat.zero_le _) (Nat.zero_le _)
  exact (u.aligned (k:=k-289) b).lift (firstMark p x y) g

theorem correct (p x y : Nat) :
    detects (initial p) ((code p plan).row (Growth.input x y)) ↔
      detector.eventually ((code p plan).row (Growth.input x y)) := by
  rw [encoded _ _ _ _ (planned p y)]
  constructor
  · rintro ⟨k,b⟩
    obtain ⟨t,n,_,_,g⟩ := agreement p x y (k:=k) (.inl b)
    exact ⟨t+n,g.1⟩
  rintro ⟨k,b⟩
  obtain ⟨t,_,g,_⟩ := agreement p x y (k:=k) (.inr b)
  exact ⟨t,g.1⟩

theorem realizes (p x y : Nat) :
    Halts (Two.step (program p)) (Two.stopped (program p)) (test p 0 x y) ↔
      detects (initial p) ((code p plan).row (Growth.input x y)) :=
  (Sum.realizes p x y).trans (correct p x y).symm

end Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.Cancel.Feedback.Cascade.Division.Store.Sum.Chase
