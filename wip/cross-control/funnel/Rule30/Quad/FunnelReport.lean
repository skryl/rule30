import Rule30.Quad.FunnelPair

/-!
One gate's literal answer governs an independent access to the
same two logical records. The two reports share a fixed detector.
-/
namespace Rule30.Quad.Funnel.Pair

variable {x : Row} {p a b : Bool}

theorem Visit.common (h : Visit x p a b) :
    run x 5 15=pick p a b ∧ run x 27 1=pick p a b ∧
    run x 368 16=pick p a b ∧
    (third (run x 368) 15 ↔ pick p a b=true) ∧
    Live (run x 368) 0 1 0 :=
  ⟨h.result.record,h.result.home,h.result.selector,h.result.controls,h.result.next⟩

theorem Visit.report (h : Visit x p a b) (r : Bool) :
    (watch r).fires (run x 27) ↔ pick p a b=r := by
  have u : Ready (run x 27) 0 1 0 := h.result.reset
  rw [home u,h.common.2.1]

theorem both (p a b : Bool) :
    let x := start p a b
    let u := pick p a b
    let v := pick u a b
    run x 346 15=u ∧ run x 368 1=u ∧ run x 709 16=u ∧
    run x 714 15=v ∧ run x 736 1=v ∧ run x 1077 16=v ∧
    (third (run x 1077) 15 ↔ v=true) := by
  obtain ⟨r,t,z,_,_⟩ := (initial p a b).first.common
  obtain ⟨f,g,k,h,_⟩ := (autonomous p a b).common
  rw [←run_add] at r t z f g k h
  exact ⟨r,t,z,f,g,k,h⟩

theorem firstThree (p a b r : Bool) (t : Nat) (ht : t<1104) :
    (watch r).fires (run (start p a b) t) ↔
      (t=0 ∧ p=r) ∨ (t=368 ∧ pick p a b=r) ∨
      (t=736 ∧ pick (pick p a b) a b=r) := by
  have y := initial p a b
  obtain ⟨_,f,_,_,g,_,_⟩ := both p a b
  rw [timed (show Ready (start p a b) 0 1 0 from prepared _ _ _)]
  constructor
  · rintro ⟨z,w⟩
    rcases (show t=0 ∨ t=368 ∨ t=736 by omega) with e|e|e
    · subst t; exact .inl ⟨rfl,y.fieldP.symm.trans w⟩
    · subst t; exact .inr (.inl ⟨rfl,f.symm.trans w⟩)
    subst t; exact .inr (.inr ⟨rfl,g.symm.trans w⟩)
  rintro (⟨rfl,e⟩|⟨rfl,e⟩|⟨rfl,e⟩)
  · exact ⟨rfl,y.fieldP.trans e⟩
  · exact ⟨rfl,f.trans e⟩
  exact ⟨rfl,g.trans e⟩

end Rule30.Quad.Funnel.Pair
