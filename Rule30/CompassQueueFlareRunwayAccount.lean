import Rule30.CompassQueueFlareRunwaySensor

/-! A soundness theorem for the packed scans. The zeroth row
is supplied explicitly. A positive intervention date changes the
indicated physical site on that tick, before the comparison. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Retry.Anchor.Runway
open Fast (Top)
open Quick.Seven.Library.Steer (Present)

def Line (x : Row) (d j : Nat) (t : Nat) : Row :=
  if d=0 then run x t else Duet.edit x d ↑j t

def Safe (d j : Nat) := d=0 ∨ ∃ k : Nat,d≤11*k ∧ (↑k:Int)+31+↑(11*k-d:Nat)<↑j

variable {x : Row} {d j z hit t n y : Nat}

theorem zeroLine : Line x d j 0=x := by
  rw [Line]
  split
  · rfl
  rw [Duet.edit,if_pos (by omega),run]

theorem nextLine : Line x d j (t+1)=
    if t+1=d then Copy.flip (Rule30.step (Line x d j t)) ↑j
    else Rule30.step (Line x d j t) := by
  by_cases e : d=0
  · rw [Line,Line,if_pos e,if_pos e,if_neg (by omega),run]
  rw [Line,Line,if_neg e,if_neg e,Duet.edit,Duet.edit]
  rcases Nat.lt_trichotomy (t+1) d with u|u|u
  · rw [if_pos u,if_neg (show t+1≠d by omega),if_pos (show t<d by omega),run]
  · rw [if_neg (show ¬t+1<d by omega),if_pos u,if_pos (show t<d by omega),
        show t+1-d=0 by omega,run,←u,run]
  rw [if_neg (by omega),if_neg (by omega),if_neg (by omega),
    show t+1-d=t-d+1 by omega,run]

theorem wind (p : Present x 0 true) (h : Safe d j) (u : Nat) : Wind (Line x d j u) u := by
  rw [Line]
  split
  · exact cold p u
  rename_i hd
  obtain ⟨k,m,b⟩ := h.resolve_left hd
  rw [Duet.edit]
  split
  · exact cold p u
  have q := vetoWind p m b (u-d)
  rwa [Nat.add_sub_of_le (by omega)] at q

theorem nextTop (p : Wind (Line x d j t) t) (h : Top (Line x d j t) (-10) z) :
    Top (Line x d j (t+1)) (-10) (advance d j z t) := by
  rw [nextLine,advance,strides]
  have q := Duet.nextTop p h
  split
  · intro i
    rw [Copy.flip,q i,Nat.testBit_xor,show 1<<<(j+10)=2^(j+10) by
      rw [Nat.shiftLeft_eq,Nat.one_mul],Nat.testBit_two_pow]
    split
    · rename_i e
      rw [decide_eq_true (by omega),Bool.xor_true]
    rename_i e
    rw [decide_eq_false (by omega),Bool.xor_false]
  exact q

theorem through (g : ∀ t, Wind (Line x d j t) t) (h : Top (Line x d j t) (-10) z)
    (q : scan d j hit n t z y=true) :
    ∀ u<n,alarm.fires (Line x d j (t+u)) ↔ t+u=hit := by
  induction n generalizing z t with
  | zero => intro _ l;omega
  | succ n ih =>
    rw [scan,Bool.and_eq_true,beq_iff_eq] at q
    intro u l
    cases u with
    | zero => rw [Nat.add_zero,active h,q.1,beq_iff_eq]
    | succ u =>
      rw [show t+(u+1)=t+1+u by omega]
      exact ih (nextTop (g t) h) q.2 u (by omega)

theorem account (p : Present x 0 true) (s : Safe d j)
    (h : Top x (-10) (beginning z)) (q : Good d j hit z) (u : Nat) :
    alarm.fires (Line x d j u) ↔ u<28644 ∧ u=hit := by
  obtain ⟨y,r⟩ := q
  by_cases l : u<28644
  · have w := through (wind p s) (by rw [zeroLine];exact h) r u l
    simpa [l] using w
  exact iff_of_false (permanent (wind p s u) (by omega)) (by omega)

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Retry.Anchor.Runway
