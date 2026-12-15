import Rule30.DoubleTapePentColumnRead

/-! Four samples detect exactly the zero outputs of an arbitrary sequence
of five-state maps. The test slides by one tick, including initialization.
No property of the first 1118 samples of any pass is required. -/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape.Pent.PeriodTest.Pulse
open Two.Feedback Control Routing.Op Ruler
set_option Elab.async false

open Beat (trace strip plain)
variable {s : Nat → State} {f : Nat → Bool} {i t : Nat}

def View (f : Nat → Bool) (s : Nat → State) :=
  ∀ i t, 1118≤t → t<6566 → f (6566*i+t)=strip true false (s i) true t

def found (f : Nat → Bool) (t : Nat) : Prop :=
  f t=true ∧ f (t+101)=false ∧ f (t+4680)=false ∧ f (t+4781)=true

theorem view {p : Stream} (h : Flash.Regular 10 p) (q : State) :
    View (trace (Stream.input p q)) (sample p q) := by
  intro i t l u
  rw [later_sample h q i l u,exceptional (q:=sample p q i) l]

theorem View.mid (h : View f s) (i : Nat) (l : 1118≤t) (u : t<6033) :
    f (6566*i+t)=Beat.pulse true (s i) (t-1118) := by
  rw [h i t l (by omega),strip,show Beat.delay true=1118 by rfl,
    show Beat.period true=6566 by rfl,if_neg (by omega),if_neg (by omega)]

theorem View.steady (h : View f s) (i : Nat) (l : 1253<t) (u : t<5932) :
    f (6566*i+t)=f (6566*i+t+101) := by
  rw [Nat.add_assoc,h.mid i (by omega) (by omega),h.mid i (t:=t+101) (by omega) (by omega),
      Beat.pulse,Beat.pulse,if_neg (by omega),if_neg (by omega),plain,plain,stock,stock]
  apply bit.same
  omega

theorem View.guard (h : View f s) (i : Nat) (u : t<6566)
    (e : found f (6566*i+t)) : 1118≤t ∧ t<5932 := by
  have ne : f (6566*i+t+4680)≠f (6566*i+t+4781) := by rw [e.2.2.1,e.2.2.2];decide
  constructor
  · apply Decidable.byContradiction;intro l
    apply ne
    rw [show 6566*i+t+4680=6566*i+(t+4680) by omega,show 6566*i+t+4781=6566*i+(t+4680)+101 by omega]
    exact h.steady i (t:=t+4680) (by omega) (by omega)
  apply Decidable.byContradiction;intro l
  apply ne
  rw [show 6566*i+t+4680=6566*(i+1)+(t-1886) by omega,
    show 6566*i+t+4781=6566*(i+1)+(t-1886)+101 by omega]
  exact h.steady (i+1) (by omega) (by omega)

theorem View.drop (h : View f s) (i : Nat) (l : 1118≤t) (u : t<5932) :
    f (6566*i+t)=true ∧ f (6566*i+t+101)=false ↔ t=1253 ∧ s i=0 := by
  rw [Nat.add_assoc,h.mid i l (by omega),h.mid i (t:=t+101) (by omega) (by omega)]
  have r : plain true (t+101-1118)=plain true (t-1118) := by
    rw [plain,plain,stock,stock];apply bit.same;omega
  by_cases d : t=1253
  · subst t
    rw [Beat.pulse,Beat.pulse,if_neg (show ¬(true=true ∧ s i=0 ∧ 1253+101-1118=135) by omega),
      r,show plain true (1253-1118)=false by decide +kernel]
    simp
  rw [Beat.pulse,Beat.pulse,if_neg (by omega),r]
  split <;> simp [d] <;> intro k <;> simp [k]


theorem View.pass (h : View f s) (i : Nat) (u : t<6566) :
    found f (6566*i+t) ↔ t=1253 ∧ s i=0 := by
  constructor
  · intro e
    obtain ⟨a,b⟩ := h.guard i u e
    exact (h.drop i a b).mp ⟨e.1,e.2.1⟩
  rintro ⟨rfl,v⟩
  have d := (h.drop i (t:=1253) (by decide) (by decide)).mpr ⟨rfl,v⟩
  refine ⟨d.1,d.2,?_⟩
  rw [Nat.add_assoc,Nat.add_assoc,h i _ (by decide) (by decide),h i _ (by decide) (by decide),v]
  decide +kernel

theorem View.events (h : View f s) (t : Nat) :
    found f t ↔ ∃ i,t=6566*i+1253 ∧ s i=0 := by
  have e := h.pass (t/6566) (t:=t%6566) (by omega)
  rw [Nat.div_add_mod] at e
  rw [e]
  constructor
  · rintro ⟨r,w⟩;exact ⟨t/6566,by omega,w⟩
  rintro ⟨i,r,w⟩
  rw [show t/6566=i by omega]
  exact ⟨by omega,w⟩

def complete (f : Nat → Bool) (t : Nat) := 4781≤t ∧ found f (t-4781)

theorem View.complete (h : View f s) (t : Nat) :
    Pulse.complete f t ↔ ∃ i,t=6566*i+6034 ∧ s i=0 := by
  rw [Pulse.complete,h.events]
  constructor
  · rintro ⟨l,i,d,w⟩;exact ⟨i,by omega,w⟩
  rintro ⟨i,d,w⟩;exact ⟨by omega,i,by omega,w⟩

end Rule30.Rotor.Front.Pair.Compass.DoubleTape.Pent.PeriodTest.Pulse
