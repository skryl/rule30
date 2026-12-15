import Rule30.CompassQueueFlareColumn

/-! All raw ticks count, including the pair straddling a strobe. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Column
variable {x : Row} {n k t : Nat}

theorem before (h : Armed x (site n))
    (q : ∀ i ≤ t+2, ¬lit (run x i)) : run x t 2 = idle (offset n t) := by
  by_cases e : ∃ j≤t/11,release x (site n) j
  · obtain ⟨k,l,v⟩ := e
    obtain ⟨j,p⟩ := earliest (x:=x) (a:=site n) ⟨k,v⟩
    have g : j≤k := by
      by_cases w : k<j
      · exact False.elim (p.2 _ w v)
      omega
    have d : t+2<11*j+flightTime n := by
      by_cases s : 11*j+flightTime n≤t+2
      · exact False.elim (q _ s (h.report p).1)
      omega
    have u := incoming ((h.start p).run (t-11*j)) (by omega)
    rw [←run_add,show 11*j+(t-11*j)=t by omega,Nat.zero_add] at u
    rw [u,idle,idle]
    exact same (by unfold offset;omega)
  exact waiting h (fun j l v => e ⟨j,l,v⟩)

theorem quiet (h : Armed x (site n)) (q : ∀ i≤t+2, ¬lit (run x i)) : ¬pair x t := by
  rintro ⟨a,b⟩
  rw [before h q] at a
  by_cases r : ∀ i≤t+3, ¬lit (run x i)
  · have z := before (t:=t+1) h r
    rw [z,show offset n (t+1) = offset n t+39 by unfold offset;omega] at b

    rcases uninterrupted (z:=offset n t) (by unfold offset site;omega) with v|v
    · exact Bool.false_ne_true (a.symm.trans v)
    exact Bool.false_ne_true (b.symm.trans v)
  have u : first x (t+3) := by
    refine ⟨Classical.byContradiction fun l => r ?_,fun i g => q i (by omega)⟩
    intro i l'
    rcases Nat.eq_or_lt_of_le l' with rfl|l'
    · exact l
    exact q i (by omega)
  obtain ⟨k,_,e⟩ := (h.exact _).mp u
  unfold flightTime at e
  rw [idle,same (j:=40+39*15) (by unfold offset site;omega)] at a
  revert a
  decide

theorem complete (h : Armed x (site n)) (u : first x (t+2)) : initialPair x t := by
  obtain ⟨k,p,r⟩ := (h.exact _).mp u
  have g := h.start p
  have l : 11*k≤t := by unfold flightTime at r;omega
  refine ⟨⟨?_,?_⟩,fun i v => quiet h (fun j w => u.2 _ (by omega))⟩
  · have e := contact (g.run (t-11*k)) (.inl (by omega))
    rwa [←run_add,show 11*k+(t-11*k)=t by omega] at e
  have e := contact (g.run (t+1-11*k)) (.inr (by omega))
  rwa [←run_add,show 11*k+(t+1-11*k)=t+1 by omega] at e

theorem time (h : Armed x (site n)) : initialPair x t ↔ first x (t+2) := by
  refine ⟨fun a => ?_,complete h⟩

  have z : rings x := by
    apply Classical.byContradiction
    intro l
    exact quiet h (fun j _ v => l ⟨j,v⟩) a.1
  obtain ⟨i,p⟩ := earliest (h.detector.mp z)
  let j := 11*i+flightTime n-2
  have u := h.report p
  rw [show 11*i+flightTime n=j+2 by unfold j flightTime;omega] at u
  rcases Nat.lt_trichotomy t j with l|l|l
  · exact False.elim (quiet h (fun r d => u.2 _ (by omega)) a.1)
  · rwa [l]
  exact False.elim (a.2 _ l (complete h u).1)

theorem equivalence (h : Armed x (site n)) : detects x ↔ rings x := by
  constructor
  · rintro ⟨i,z⟩
    exact Classical.byContradiction fun l => quiet h (fun j _ v => l ⟨j,v⟩) z
  intro g
  obtain ⟨k,p⟩ := earliest (h.detector.mp g)
  have u := h.report p
  rw [show 11*k+flightTime n=11*k+flightTime n-2+2 by unfold flightTime;omega] at u
  exact ⟨_,(complete h u).1⟩

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Column
