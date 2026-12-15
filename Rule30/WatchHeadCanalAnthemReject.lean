import Rule30.WatchHeadCanalAnthemCheck

/-! The finite check controls the whole infinite row across the
three physical interventions and gives an all-time lock. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Anthem

variable (n : Nat) (u : Choices)

private theorem stageOne :
    trace (board n u.input) (site n) 0 18 ∧
    ∃z, headRow n u=lay (site n) 18 z ∧ inspect (second u) 100 18 z=true := by
  obtain ⟨a,z,h,e⟩ := inspected (checked u) (site n)
  refine ⟨a,_,?_,h⟩
  rw [headRow,board,e,show site n+65=site n+1+↑(64:Nat) by omega,Chime.set]

private theorem stageTwo :
    trace (headRow n u) (site n) 18 100 ∧
    ∃z, pairRow n u=lay (site n) 118 z ∧ inspect (third u) 136 118 z=true := by
  obtain ⟨_,z,e,g⟩ := stageOne n u
  obtain ⟨a,y,h,r⟩ := inspected g (site n)
  rw [e]
  refine ⟨a,_,?_,h⟩
  rw [pairRow,e,r,
    show site n+164=site n+1+↑(163:Nat) by omega,Chime.set,
    show site n+158=site n+1+↑(157:Nat) by omega,Chime.set]

private theorem stageThree :
    trace (pairRow n u) (site n) 118 136 ∧
    (u≠allHigh → ∃z, lastRow n u=lay (site n) 254 z ∧
      inspect sleeps (lock u-254) 254 z=true) := by
  obtain ⟨_,z,e,g⟩ := stageTwo n u
  obtain ⟨a,y,h,r⟩ := inspected g (site n)
  rw [e]
  refine ⟨a,?_⟩
  intro l
  rw [third,if_neg l] at h
  refine ⟨_,?_,h⟩
  rw [lastRow,e,r,
    show site n+294=site n+1+↑(293:Nat) by omega,Chime.set,
    show site n+292=site n+1+↑(291:Nat) by omega,Chime.set]

theorem bound : 254≤lock u ∧ lock u≤1547 := by
  unfold lock
  repeat first | split | omega

theorem reject (l : u≠allHigh) :
    Off (lastRow n u) (site n) ∧ Locked (run (lastRow n u) (lock u-254)) (site n) (lock u) := by
  obtain ⟨z,e,h⟩ := (stageThree n u).2 l
  rw [e]
  refine ⟨silent h _,?_⟩
  obtain ⟨a,y,j,q⟩ := inspected h (site n)
  rw [Nat.add_sub_cancel' (bound u).1] at j q
  rw [q]
  rw [sleeps,decide_eq_true_eq] at j
  refine ⟨lower _ _ _,y%2^11,j,?_⟩
  intro i hi
  rw [upper,Nat.testBit_mod_two_pow,decide_eq_true hi,Bool.true_and]

theorem stays (l : u≠allHigh) (t : Nat) : Lower (path n u t) (site n) t := by
  rw [path]
  split
  · rename_i g
    simpa using ((stageOne n u).1.1 _ g).1
  split
  · rename_i g
    have h := ((stageTwo n u).1.1 (t-18) (by omega)).1
    rwa [Nat.add_sub_cancel' (by omega : 18≤t)] at h
  split
  · rename_i g
    have h := ((stageThree n u).1.1 (t-118) (by omega)).1
    rwa [Nat.add_sub_cancel' (by omega : 118≤t)] at h
  have s (i : Nat) : Lower (run (lastRow n u) i) (site n) (254+i) := by
    induction i with
    | zero =>
      obtain ⟨z,e,_⟩ := (stageThree n u).2 l
      rw [e];exact lower _ _ _
    | succ i ih => exact ih.next (by simpa using (reject n u l).1 0 i)
  simpa only [Nat.add_sub_cancel' (by omega : 254≤t)] using s (t-254)

theorem safe (l : u≠allHigh) : Prime.Wire.regular n (path n u) := by
  intro t
  apply Watched.Control.Seven.Edge.Sound.normal
  simpa only [site,Int.sub_self] using Fork.westward (stays n u l t) n

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Anthem
