import Rule30.DoubleTapePentFiveEarly

/-! Recover each label after the first pass by offset 1702.
An alternative later read with the same eight bits covers startup. -/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape.Pent.FiveRead
open Two.Feedback Control Routing.Op Ruler
set_option Elab.async false

variable {q : State} {s : Nat → State} {f : Nat → Bool} {t : Nat}

theorem View.readyPass (h : View f s) (i : Nat) (b : t<6566) (q : State) :
    ready q f (6566*i+t) ↔ 0<i ∧ t=1197 ∧ s i=q := by
  constructor
  · intro a
    obtain ⟨l,rfl⟩ := h.aligned i b a
    exact ⟨l,rfl,unique (h.letter i) a.2.1⟩
  rintro ⟨l,rfl,rfl⟩
  refine ⟨by omega,h.letter i,?_⟩
  rw [show 6566*i+1197-1694=6566*(i-1)+6069 by omega]
  exact h.lock _

def quick (q : State) (f : Nat → Bool) (t : Nat) := 505≤t ∧ ready q f (t-505)

theorem View.quick (h : View f s) (q : State) (t : Nat) :
    FiveRead.quick q f t ↔ ∃ i,0<i ∧ t=6566*i+1702 ∧ s i=q := by
  have e := h.readyPass ((t-505)/6566) (t:=(t-505)%6566) (by omega) q
  rw [Nat.div_add_mod] at e
  rw [FiveRead.quick,e]
  constructor
  · rintro ⟨l,r,w,d⟩;exact ⟨_,r,by omega,d⟩
  rintro ⟨i,l,r,w⟩
  rw [show (t-505)/6566=i by omega]
  exact ⟨by omega,l,by omega,w⟩

def short (q : State) (f : Nat → Bool) (t : Nat) :=
  4872≤t ∧ symbol q f (t-4872) ∧ lock f t

theorem View.both (h : View f s) (q : State) (i : Nat) (b : t<6566)
    (a : symbol q f (6566*i+t)) (v : FiveRead.lock f (6566*i+t+4872)) :
    t=1197 ∧ s i=q := by
  have w : f (6566*i+t+4771)≠f (6566*i+t+4872) := by
    rw [show 6566*i+t+4771=6566*i+t+4872-101 by omega,v.2.1,v.1];decide
  by_cases e : t<1197
  · apply False.elim;apply w
    rw [show 6566*i+t+4771=6566*i+(4771+t) by omega,
        show 6566*i+t+4872=6566*i+(4771+t)+101 by omega]
    exact h.steady i (by omega) (by omega)
  by_cases r : 5563≤t
  · apply False.elim;apply w
    rw [show 6566*i+t+4771=6566*(i+1)+(t-1795) by omega,
        show 6566*i+t+4872=6566*(i+1)+(t-1795)+101 by omega]
    exact h.steady (i+1) (by omega) (by omega)
  by_cases m : 1626≤t
  · have n : tap q≤404 := by unfold tap;omega
    have eq := h.steady i (t:=t+tap q) (by omega) (by omega)
    rw [←Nat.add_assoc,a.1,a.2.1] at eq
    cases eq
  rw [show 6566*i+t+4872=6566*i+6069+(t-1197) by omega] at v
  have d := h.locked i (t-1197) (by omega) v
  have u : t=1197 := by omega
  subst t
  exact ⟨rfl,unique (h.letter i) a⟩

theorem View.short (h : View f s) (q : State) (t : Nat) :
    FiveRead.short q f t ↔ complete q f t := by
  rw [FiveRead.short,h.events]
  constructor
  · rintro ⟨l,a,v⟩
    let i := (t-4872)/6566
    let r := (t-4872)%6566
    have b : t-4872=6566*i+r := (Nat.div_add_mod _ _).symm
    rw [b] at a
    rw [show t=6566*i+r+4872 by omega] at v
    obtain ⟨d,w⟩ := h.both q i (t:=r) (by unfold r;omega) a v
    exact ⟨_,by omega,w⟩
  rintro ⟨i,rfl,rfl⟩
  exact ⟨by omega,by rw [show 6566*i+6069-4872=6566*i+1197 by omega];exact h.letter i,h.lock _⟩

end Rule30.Rotor.Front.Pair.Compass.DoubleTape.Pent.FiveRead
