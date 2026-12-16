import Rule30.ForwardLoomSelvedgeStock

/-! Every visit, padding included, and every tick of the terminal
flight are covered. The detectors need no length, clock or phase. -/
namespace Rule30.ForwardLoom.Selvedge
open HiddenTile.Holly (Phase Held)
open HiddenTile.Holly.Home.Nine

def dates (f : Feed) (i : Phase) (n t : Nat) := ∃k,k<n ∧ t=anchor k ∧
  active (f k) (state f 0 i k)

variable {x : Row} {f : Feed} {i : Phase} {n k t : Nat}

theorem Ready.noLate (g : Ready x f i n) (h : found x t) : t+486<anchor (count n) := by
  apply Decidable.byContradiction
  intro a
  let u := t+486-anchor (count n)
  have p := h 486 (by decide)
  have q := h 587 (by decide)
  rw [show beat 0 486=false by decide,show t+486=anchor (count n)+u by unfold u;omega,
    g.quiet] at p
  rw [show beat 0 587=true by decide,
    show t+587=anchor (count n)+(u+101) by unfold u;omega,
    g.quiet,cyclic _ _ u (by omega),p] at q
  contradiction

theorem Ready.excluded (g : Ready x f i n) (h : found x t) (q : k≤count n)
    (a : t+486<anchor k) (l : anchor k≤t+4096) : False := by
  let s := period*k+700-t
  obtain ⟨u,v⟩ := high s
  unfold anchor at a l
  rw [←h _ (by unfold s;omega),
    show t+(s+u.val)=period*k+(700+u.val) by unfold s;omega,g.blank k q] at v
  contradiction

theorem Ready.aligned (g : Ready x f i n) (h : found x t) (e : k<count n)
    (a : anchor k≤t+486) (l : t+587≤anchor k+9500) : k<n ∧ t=anchor k ∧
    active (f k) (state f 0 i k) := by
  let u := t+486-anchor k
  have q := h 486 (by decide)
  have b := h 587 (by decide)
  rw [show beat 0 486=false by decide,show t+486=anchor k+u by unfold u;omega,
    g.hears _ _ e (by unfold u;omega)] at q
  rw [show beat 0 587=true by decide,show t+587=anchor k+(u+101) by unfold u;omega,
    g.hears _ _ e (by unfold u;omega)] at b
  obtain ⟨p,z⟩ := drop _ _ _ q b
  have r : k<n := by
    apply Decidable.byContradiction
    intro d
    have l := p.1
    rw [Selvedge.quiet,if_neg d] at l
    exact absurd l (by decide)
  rw [kept _ _ _ _ (by omega),Selvedge.quiet,if_pos r] at p
  exact ⟨r,by unfold u at z;omega,p⟩

theorem Ready.necessary (g : Ready x f i n) (h : found x t) : dates f i n t := by
  have a : 952≤t+486 := by
    apply Decidable.byContradiction;intro p
    exact g.excluded h (Nat.zero_le _) (by unfold anchor;omega) (by unfold anchor;omega)
  let k := (t+486-952)/period
  have z : anchor k≤t+486 ∧ t+486<anchor (k+1) := by unfold k anchor period;omega
  have q : k<count n := by
    have v := g.noLate h
    unfold anchor period at *
    omega
  have u : t+587≤anchor k+9500 := by
    apply Decidable.byContradiction;intro b
    exact g.excluded h q z.2 (by unfold anchor period at *;omega)
  exact ⟨k,g.aligned h q z.1 u⟩

theorem Ready.sufficient (g : Ready x f i n) (h : dates f i n t) :
    detector.fires (run x t) := by
  obtain ⟨k,l,rfl,e⟩ := h
  obtain ⟨_,q⟩ := g.turn k l
  rw [anchor,run_add]
  exact emitted q e

theorem Ready.alarm (g : Ready x f i n) (t : Nat) :
    (found x t ↔ dates f i n t) ∧
    (detector.fires (run x t) ↔ dates f i n t) :=
  ⟨⟨g.necessary,fun h => confirmed (g.sufficient h)⟩,
    ⟨fun h => g.necessary (confirmed h),g.sufficient⟩⟩

end Rule30.ForwardLoom.Selvedge
