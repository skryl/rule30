import Rule30.DoubleTapePentFiveView

/-! A fixed predicate on one vertical window recovers all five symbols.
The elapsed period, current phase and initial state are absent from
the predicate. It is evaluated with unit stride. -/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape.Pent.FiveRead
open Two.Feedback Control Routing.Op Ruler
set_option Elab.async false

variable {q r : State} {f : Nat → Bool} {s : Nat → State} {t : Nat}

def tap (q : State) := 404-101*q.val

def symbol (q : State) (f : Nat → Bool) (t : Nat) :=
  f (t+tap q)=false ∧ f (t+tap q+101)=true ∧
    ∀ r : State,r.val<q.val → f (t+tap r)=true

def guard (f : Nat → Bool) (t : Nat) :=
  f (t+4771)≠f (t+4872) ∧
    ∀ j : Fin 429,f (t+4342+j.val)=f (t+4342+j.val+101)

def found (q : State) (f : Nat → Bool) (t : Nat) := symbol q f t ∧ guard f t
def complete (q : State) (f : Nat → Bool) (t : Nat) := 4872≤t ∧ found q f (t-4872)

theorem tapEq (q : State) : 1197+tap q=slot q := by unfold tap slot;omega

theorem View.letter (h : View f s) (i : Nat) :
    symbol (s i) f (6566*i+1197) := by
  have b := geometry (s i)
  unfold symbol
  have e₀ (a : State) : 6566*i+1197+tap a=6566*i+slot a := by rw [Nat.add_assoc,tapEq]
  rw [e₀]
  refine ⟨h.low i,?_,?_⟩
  · rw [Nat.add_assoc,h.late _ _ (by omega) (by omega)]
    exact high
  intro r u
  have e := geometry r
  rw [e₀,h.late _ _ (by unfold slot;omega) (by omega)]
  exact e.2.2.2.2

theorem unique (a : symbol q f t) (b : symbol r f t) : q=r := by
  apply Fin.ext
  rcases Nat.lt_trichotomy q.val r.val with l|e|l
  · exact absurd ((b.2.2 _ l).symm.trans a.1) (by decide)
  · exact e
  exact absurd ((a.2.2 _ l).symm.trans b.1) (by decide)

theorem View.guard (h : View f s) (i : Nat) :
    FiveRead.guard f (6566*i+1197) := by
  constructor
  · rw [Nat.add_assoc,Nat.add_assoc]
    exact h.broken i
  intro j
  rw [show 6566*i+1197+4342+j.val=6566*i+(5539+j.val) by omega]
  exact h.steady i (by omega) (by omega)

theorem View.align (h : View f s) (i : Nat) (b : t<6566)
    (a : found q f (6566*i+t)) : t=1197 := by
  have wrong := a.2.1
  by_cases e : t<1197
  · apply False.elim;apply wrong
    rw [show 6566*i+t+4771=6566*i+(t+4771) by omega,
        show 6566*i+t+4872=6566*i+(t+4771)+101 by omega]
    exact h.steady i (by omega) (by omega)
  by_cases l : 5563≤t
  · apply False.elim;apply wrong
    rw [show 6566*i+t+4771=6566*(i+1)+(t-1795) by omega,
        show 6566*i+t+4872=6566*(i+1)+(t-1795)+101 by omega]
    exact h.steady (i+1) (by omega) (by omega)
  by_cases m : 1626≤t
  · have n : tap q≤404 := by unfold tap;omega
    have eq := h.steady i (t:=t+tap q) (by omega) (by omega)
    rw [←Nat.add_assoc,a.1.1,a.1.2.1] at eq
    contradiction
  by_cases w : t=1197
  · exact w
  have eq := a.2.2 ⟨1626-t,by omega⟩
  dsimp only at eq
  rw [show 6566*i+t+4342+(1626-t)=6566*i+5968 by omega,Nat.add_assoc] at eq
  exact False.elim (h.broken i eq)

theorem View.pass (h : View f s) (i : Nat) (q : State) (u : t<6566) :
    found q f (6566*i+t) ↔ t=1197 ∧ s i=q := by
  constructor
  · intro e
    have l := h.align i u e
    subst t
    exact ⟨rfl,unique (h.letter i) e.1⟩
  rintro ⟨rfl,rfl⟩
  exact ⟨h.letter i,h.guard i⟩


theorem View.starts (h : View f s) (q : State) (t : Nat) :
    found q f t ↔ ∃ i,t=6566*i+1197 ∧ s i=q := by
  constructor
  · intro a
    have e := h.pass (t/6566) q (t:=t%6566) (by omega)
    rw [Nat.div_add_mod] at e
    obtain ⟨l,w⟩ := e.mp a
    exact ⟨_,by rw [←l,Nat.div_add_mod],w⟩
  rintro ⟨i,rfl,w⟩
  exact (h.pass i _ (by decide)).mpr ⟨rfl,w⟩

theorem View.events (h : View f s) (q : State) (t : Nat) :
    complete q f t ↔ ∃ i,t=6566*i+6069 ∧ s i=q := by
  rw [complete,h.starts]
  constructor
  · rintro ⟨l,i,d,e⟩;exact ⟨i,by omega,e⟩
  rintro ⟨i,d,e⟩;exact ⟨by omega,i,by omega,e⟩

theorem events {p : Stream} (a : Flash.Regular 10 p) (r q : State) (t : Nat) :
    complete q (read (run (Stream.input p r))) t ↔
      ∃ i,t=6566*i+6069 ∧ Stream.state p r (i+1)=q :=
  (stream a r).view.events q t

end Rule30.Rotor.Front.Pair.Compass.DoubleTape.Pent.FiveRead
