import Rule30.CompassGrowthCounterRaceChaseRank

/-!
A bound for the proof and replay tests only. The observer
does not receive either counter, a bound, or a list of visits.
The first visit to stop or bonus always occurs. Stopping at
that visit decides both outcomes, including eternal silence.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.Cancel.Feedback.Cascade.Division.Store.Sum.Chase

variable {p : Nat} {w w' : Watch p} {c : State p}
  {a : Pair} {e : Spare} {z : Row} {d t : Nat}

def parked (w : Watch p) := w.wait.val=0 ∧ (w.pc=.stop ∨ w.pc=.bonus)
def Park (w : Watch p) (z : Row) (t : Nat) :=
  parked (travel w z t) ∧ ∀ i<t,¬parked (travel w z i)

theorem Park.lift (h : Park w' (run z d) t) (f : travel w z d=w')
    (u : ∀ i<d,¬parked (travel w z i)) : Park w z (d+t) := by
  subst w'
  refine ⟨by rw [plus];exact h.1,?_⟩
  intro i l b
  by_cases q : i<d
  · exact u i q b
  rw [show i=d+(i-d) by omega,plus] at b
  exact h.2 _ (by omega) b

theorem Park.read (h : Park w z t) : detects w z ↔ (travel w z t).pc=.stop := by
  constructor
  · rintro ⟨k,r⟩
    have l : t≤k := Nat.le_of_not_lt (fun f => h.2 k f ⟨r.1,.inl r.2⟩)
    obtain ⟨v,b|b⟩ := h.1
    · exact b
    rw [←Nat.add_sub_of_le l,plus] at r
    generalize travel w z t=g at v b r
    rcases g with ⟨pc,e,⟨u,q⟩,a⟩
    dsimp only at v b
    subst pc;subst u
    exact False.elim (asleep p a e (run z t) _ r)
  exact fun b => ⟨t,h.1.1,b⟩

theorem At.finite (u : At p c a e z) :
    ∃ t≤286*rank c,Park (mark c.pc e a) z t := by
  generalize g : rank c=n
  induction n using Nat.strongRecOn generalizing c a e z with
  | ind n ih =>
    by_cases f : active c
    · obtain ⟨d,a',e',l,b,r,s,m⟩ := u.instruction f
      have k := u.smaller f
      obtain ⟨t,j,h⟩ := ih _ (show rank (Two.step (program p) c)<n by omega) s rfl
      refine ⟨d+t,by omega,h.lift r ?_⟩
      intro i q v
      obtain rfl := (m i q).1 v.1
      exact v.2.elim f.1 f.2
    have q : c.pc=.stop ∨ c.pc=.bonus := by
      by_cases h : c.pc=.stop
      · exact .inl h
      by_cases e : c.pc=.bonus
      · exact .inr e
      exact False.elim (f ⟨h,e⟩)
    exact ⟨0,Nat.zero_le _,⟨rfl,q⟩,fun _ l => False.elim (Nat.not_lt_zero _ l)⟩

def deadline (x y : Nat) := 289+286*(x+40*y+2)

theorem finite (p x y : Nat) :
    let z := (code p plan).row (Growth.input x y)
    ∃ t≤deadline x y,Park (initial p) z t ∧
      (Halts (Two.step (program p)) (Two.stopped (program p)) (test p 0 x y) ↔
      (travel (initial p) z t).pc=.stop) := by
  have b := realizes p x y
  rw [encoded _ _ _ _ (planned p y)] at b
  dsimp only
  rw [encoded _ _ _ _ (planned p y)]
  have u : At p (test p 0 x y) dock 0 (run (board p x (plan y)) 289) :=
    .check x y 0 (Nat.zero_le _) (Nat.zero_le _)
  obtain ⟨t,l,h⟩ := u.finite
  have g := h.lift (firstMark p x y) (by
    intro i f v
    rw [initial,pause _ _ _ _ (by decide) (by omega),parked,pending] at v
    dsimp only at v;omega)
  exact ⟨_,Nat.add_le_add_left l _,g,b.trans g.read⟩

end Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.Cancel.Feedback.Cascade.Division.Store.Sum.Chase
