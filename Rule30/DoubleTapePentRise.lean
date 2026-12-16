import Rule30.DoubleTapePentPulsePackets

/-! Detect a zero on the sample itself, from the second pass onward.
The preceding pass supplies a guard entirely before the current reading.
All loading intervals may be arbitrary, even in the preceding pass. -/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape.Pent.PeriodTest.Pulse
open Two.Feedback Control Routing.Op Ruler
set_option Elab.async false

open Beat (strip plain)
variable {s : Nat → State} {f : Nat → Bool} {t : Nat}

def rise (f : Nat → Bool) (t : Nat) :=
  1853≤t ∧ f (t-1853)=false ∧ f (t-1752)=true ∧ f (t-101)=false ∧ f t=true

theorem View.guardRise (h : View f s) (i : Nat) (u : t<6566)
    (e : rise f (6566*i+t)) : 1219≤t ∧ t<6033 := by
  have ne : f (6566*i+t-1853)≠f (6566*i+t-1752) := by rw [e.2.1,e.2.2.1];decide
  have a := e.1
  constructor
  · apply Decidable.byContradiction;intro l
    apply ne
    rw [show 6566*i+t-1853=6566*(i-1)+(4713+t) by omega,
      show 6566*i+t-1752=6566*(i-1)+(4713+t)+101 by omega]
    exact h.steady (i-1) (by omega) (by omega)
  apply Decidable.byContradiction;intro l
  apply ne
  rw [show 6566*i+t-1853=6566*i+(t-1853) by omega,
    show 6566*i+t-1752=6566*i+(t-1853)+101 by omega]
  exact h.steady i (by omega) (by omega)

theorem View.up (h : View f s) (i : Nat) (l : 1219≤t) (u : t<6033) :
    f (6566*i+t-101)=false ∧ f (6566*i+t)=true ↔ t=1253 ∧ s i=0 := by
  rw [show 6566*i+t-101=6566*i+(t-101) by omega,h.mid i (by omega) (by omega),
    h.mid i (t:=t) (by omega) u]
  have r : plain true (t-101-1118)=plain true (t-1118) := by
    rw [plain,plain,stock,stock];apply bit.same;omega
  by_cases d : t=1253
  · subst t
    rw [Beat.pulse,Beat.pulse,if_neg (show ¬(true=true ∧ s i=0 ∧ 1253-101-1118=135) by omega),
      r,show plain true (1253-1118)=false by decide +kernel]
    simp
  rw [Beat.pulse,Beat.pulse,if_neg (show ¬(true=true ∧ s i=0 ∧ t-1118=135) by omega),r]
  split <;> simp [d] <;> intro k <;> simp [k]

theorem View.risePass (h : View f s) (i : Nat) (u : t<6566) :
    rise f (6566*i+t) ↔ 0<i ∧ t=1253 ∧ s i=0 := by
  constructor
  · intro e
    obtain ⟨a,b⟩ := h.guardRise i u e
    obtain ⟨r,w⟩ := (h.up i a b).mp e.2.2.2
    exact ⟨by have := e.1;omega,r,w⟩
  rintro ⟨l,rfl,v⟩
  refine ⟨by omega,?_,?_,(h.up i (t:=1253) (by decide) (by decide)).mpr ⟨rfl,v⟩⟩
  · rw [show 6566*i+1253-1853=6566*(i-1)+5966 by omega,
      h _ 5966 (by decide) (by decide),exceptional (by decide),if_neg (by decide)]
    decide +kernel
  rw [show 6566*i+1253-1752=6566*(i-1)+6067 by omega,
    h _ 6067 (by decide) (by decide),exceptional (by decide),if_neg (by decide)]
  decide +kernel

theorem View.rise (h : View f s) (t : Nat) :
    Pulse.rise f t ↔ ∃ i,0<i ∧ t=6566*i+1253 ∧ s i=0 := by
  have e := h.risePass (t/6566) (t:=t%6566) (by omega)
  rw [Nat.div_add_mod] at e
  rw [e]
  constructor
  · rintro ⟨l,r,w⟩;exact ⟨_,l,by omega,w⟩
  rintro ⟨i,l,r,w⟩
  rw [show t/6566=i by omega]
  exact ⟨l,by omega,w⟩

theorem View.earlier (h : View f s) (t : Nat) :
    Pulse.rise f t ↔ 1853≤t ∧ Pulse.complete f (t+4781) := by
  rw [h.rise,h.complete]
  constructor
  · rintro ⟨i,l,r,w⟩;exact ⟨by omega,i,by omega,w⟩
  rintro ⟨l,i,r,w⟩
  exact ⟨i,by omega,by omega,w⟩

end Rule30.Rotor.Front.Pair.Compass.DoubleTape.Pent.PeriodTest.Pulse
