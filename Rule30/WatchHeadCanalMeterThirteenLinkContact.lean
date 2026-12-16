import Rule30.WatchHeadCanalMeterThirteenLinkTable

/-! Holding site 2 low for one tick buys exactly one lap.
A new high appears there thirteen ticks later. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Meter.Thirteen.Link

def Upon (x : Row) (b : Bool) (i : Nat) :=
  Lower x 0 (6+i) ∧ (response b i).holds x 0

variable {x : Row} {b : Bool} {t : Nat}

theorem Contact.atTime (h : Contact x b) (l : t≤wait b) : Upon (run x t) b t := by
  have g : ∀c : Bool,∀i : Fin (wait c),
      (response c i.val).valid (response c (i.val+1)) (6+i.val)=true := by decide +kernel
  induction t with
  | zero =>
    cases b
    · exact ⟨h.1,39,by decide,h.2⟩
    exact ⟨h.1,39,by decide,h.2⟩
  | succ i ih =>
    obtain ⟨a,q⟩ := ih (by omega)
    exact (Stage.advance a q (g b ⟨i,l⟩)).2

theorem Contact.before (h : Contact x b) (l : t<wait b) :
    Lower (run x t) 0 (6+t) ∧ ¬hit (run x t) 0 := by
  obtain ⟨a,v,u,r⟩ := h.atTime (Nat.le_of_lt l)
  have g : ∀c : Bool,∀i : Fin (wait c), ∀z∈(response c i.val).free,
      clock (6+i.val)=true ∨ ((response c i.val).val z).testBit 0=false := by decide +kernel
  refine ⟨a,?_⟩
  rintro ⟨s,w⟩
  rw [a.current] at s
  rcases g b ⟨_,l⟩ v u with e|e
  · exact Bool.false_ne_true (s.symm.trans e)
  exact Bool.false_ne_true (e.symm.trans ((r 0 (by simp [Stage.width])).trans w))

theorem Contact.up (h : Contact x b) : run x (13*hold b) 2=true := by
  obtain ⟨_,v,e,r⟩ := h.atTime (t:=13*hold b) (by cases b <;> decide)
  have g : ∀c : Bool,∀z∈(response c (13*hold c)).free,
      ((response c (13*hold c)).val z).testBit 1=true := by decide +kernel
  exact (r 1 (by simp [Stage.width])).symm.trans (g b v e)

theorem Contact.arrival (h : Contact x b) : Fire (run x (wait b)) := by
  obtain ⟨l,v,e,r⟩ := h.atTime (Nat.le_refl (wait b))
  have g : ∀c : Bool,∀z∈(response c (wait c)).free,
      ((response c (wait c)).val z).testBit 0=true := by decide +kernel
  exact ⟨l.phase (by cases b <;> decide),
    (r 0 (by simp [Stage.width])).symm.trans (g b v e)⟩

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Meter.Thirteen.Link
