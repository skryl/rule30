import Rule30.QuickStopFreeLookEdit

/-! Four ordinary returns exclude all exceptions to the
sliding warning criterion, even with an arbitrary eastern tail. -/
namespace Rule30.Quick.Stop.Free.Port.Look

variable {x : Row} {k t : Nat}

theorem criterion (a : Primed x) (p : ∀ j<4,issued x j=false) :
    (∃ u,flag x u) ↔ ¬recovers x := by
  rw [a.exact.1]
  constructor
  · rintro ⟨u,h⟩
    obtain ⟨i,_,_,e⟩ := (flag_at a).mp h
    exact ⟨_,e.1⟩
  intro g
  obtain ⟨i,f⟩ := earliest g
  have y : 4≤i := Nat.le_of_not_lt (fun l => Bool.false_ne_true ((p i l).symm.trans f.1))
  exact ⟨_,(flag_at a).mpr ⟨i-1,by omega,rfl,by rw [Nat.sub_add_cancel (by omega)];exact f⟩⟩

theorem silent (a : Primed x) (p : ∀ j<4,issued x j=false) :
    (∀ u,¬flag x u) ↔ ∀ u,run x u 3=idle u := by
  constructor
  · intro e u
    have v : ¬∃ i,issued x i=true := by
      intro g
      obtain ⟨t,h⟩ := (criterion a p).mpr (a.exact.1.mpr g)
      exact e t h
    exact a.running (k:=u+1) (fun j _ => Bool.eq_false_iff.mpr (fun y => v ⟨j,y⟩)) (by omega)
  intro g t h
  exact ((criterion a p).mp ⟨t,h⟩) ⟨0,fun j _ => by rw [g,g,period]⟩

theorem dated (a : Primed x) (l : 76≤k) {P : Prop}
    (r : ∀ u,Signal.now.alarm.fires (run x u) ↔ P ∧ u=k) :
    flag x t ↔ P ∧ t=k-43 := by
  have e : reports x (t+43) ↔ Signal.now.alarm.fires (run x (t+43)) := by
    rw [a.armed.spot,a.armed.exact_word]
    rfl
  rw [alarm a,e,r]
  exact ⟨fun g => ⟨g.2.1,by omega⟩,fun g => ⟨by omega,g.1,by omega⟩⟩

end Rule30.Quick.Stop.Free.Port.Look
