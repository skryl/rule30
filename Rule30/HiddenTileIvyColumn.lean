import Rule30.HiddenTileIvyChannel

/-! An all-one tape, regardless of its size, keeps the site
zero clock unchanged until exhaustion. -/
namespace Rule30.HiddenTile.Ivy.Count
open CTS (Program)
open Willow (Slot)
open Twig (state)
open Fifo (line loss offset Ended First)

variable {x : Row} {p : Program} {h : Nat → Nat} {k t n : Nat} {i : Slot}

theorem allowed.small (a : allowed n i) :
    Fifo.unary (Fifo.tape i) ∧ (Fifo.tape i=[] ↔ i=0) := by
  rcases a with rfl|rfl|⟨rfl,_⟩
  · exact ⟨Or.inl rfl,by decide⟩
  · exact ⟨Or.inr (Or.inr rfl),by decide⟩
  exact ⟨Or.inr (Or.inl rfl),by decide⟩

theorem Profile.zero (s : Profile p h) (a : allowed 1 i) (k : Nat) :
    line p (tape 1 i) k=[] ↔ state (maps p) 0 i k=0 := by
  rw [←(s.source a k).2,tape.empty (s.source a k).1]

theorem Loaded.lossAt (g : Loaded x p i) (s : Profile p h) (a : allowed 1 i)
    (k : Nat) (l : t<period) :
    loss (run x) p.size (period*k+t) ↔
      offset t ∧ line p (tape 1 i) k≠[] ∧ line p (tape 1 i) (k+p.size)=[] := by
  rw [loss,Ready.compareClock g (repeats p) _ _ l]
  obtain ⟨u,b⟩ := (s.source a k).1.small
  obtain ⟨w,d⟩ := (s.source a (k+p.size)).1.small
  have q := Fifo.unary.compare u w (fun z => d.mpr ((s.zero a _).mp
    (Fifo.line.done ((s.zero a _).mpr (b.mp z)) (Nat.le_add_right k p.size)))) t
  rw [Fifo.tape.round,Fifo.tape.round,ne_eq,b,d,←s.zero a,←s.zero a] at q
  exact q

theorem Loaded.clockStart (g : Loaded x p i) (s : Profile p h) (a : allowed 1 i)
    (l : i≠0) (e : Ended p (tape 1 i) n) :
    First (run x) p.size (period*(n-p.size)+24483) := by
  have f := e.positive (fun z => l ((tape.empty a).mp z))
  have u := p.positive
  constructor
  · rw [g.lossAt s a _ (by decide),ne_eq,e,e]
    exact ⟨Or.inl rfl,by omega,by omega⟩
  intro t b v
  have z := g.lossAt s a (t/period) (Nat.mod_lt t (by decide))
  rw [Nat.div_add_mod] at z
  have c := z.mp v
  rw [ne_eq,e,e] at c
  unfold period offset at *
  omega

theorem Loaded.detects (g : Loaded x p i) (s : Profile p h) (a : allowed 1 i)
    (l : i≠0) :
    (∃t,loss (run x) p.size t) ↔ Halts CTS.next CTS.halted (CTS.initial p (tape 1 i)) := by
  constructor
  · rintro ⟨t,b⟩
    have z := g.lossAt s a (t/period) (Nat.mod_lt t (by decide))
    rw [Nat.div_add_mod] at z
    exact ⟨_,(z.mp b).2.2⟩
  intro b
  obtain ⟨_,e⟩ := Fifo.ended b
  exact ⟨_,(g.clockStart s a l e).1⟩

end Rule30.HiddenTile.Ivy.Count
