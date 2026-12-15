import Rule30.HiddenTileHollySerial

/-! The detectors remain exact beyond the final command.
The last mark is a single missing high, followed by the
uninterrupted period-101 stock for every future tick. -/
namespace Rule30.HiddenTile.Holly.Home.Serial

variable {x : Row} {ms : Codebook} {i : Value} {k t : Nat}

theorem Loaded.excluded (g : Loaded x ms i) (l : k≤ms.length) (h : found x t)
    (a : t<anchor k) (b : anchor k≤t+17745) : False := by
  let v := anchor k-t
  have e : t+v=anchor k := by unfold v;omega
  apply conflict (label (value ms i k)) (d:=v) (by omega)
  · intro j
    rw [←h _ (by omega),←Nat.add_assoc,e,g.hears l _ (Or.inl (by omega))]
  intro r
  rw [←h _ (by omega),show t+(v-63)=period*k+902 by unfold anchor at *;omega,run_add]
  exact (g.after l).blank

theorem Loaded.vertical (g : Loaded x ms i) (t : Nat) :
    found x t ↔ ∃k,k≤ms.length ∧ t=anchor k ∧ value ms i k=4 := by
  constructor
  · intro h
    have l : 965≤t := by
      apply Decidable.byContradiction
      intro q
      exact g.excluded (k:=0) (by omega) h (by unfold anchor;omega) (by unfold anchor;omega)
    let k := min ((t-965)/period) ms.length
    have a : k≤ms.length ∧ anchor k≤t ∧ (k<ms.length → t<anchor (k+1)) := by
      unfold k anchor period
      omega
    have b : t≤anchor k+51791 ∨ k=ms.length := by
      apply Decidable.byContradiction
      intro q
      have u := a.2.2 (by omega)
      exact g.excluded (by omega) h u (by unfold anchor period at *;omega)
    have w := sync (label (value ms i k)) (t-anchor k) (by
      intro j
      rw [←g.hears a.1 _ (by omega),←Nat.add_assoc,Nat.add_sub_of_le a.2.1]
      exact h _ (by omega))
    exact ⟨k,a.1,by omega,distinct _ _ w.2⟩
  rintro ⟨k,q,rfl,e⟩
  intro j l
  rw [g.hears q _ (Or.inl (by omega)),e]
  rfl

theorem Loaded.shows (g : Loaded x ms 4) : detector.fires (run x 965) := by
  cases ms with
  | cons m ms => exact Cycle.shows (m:=m) (y:=tape ms) g
  | nil =>
    have q : Trigger (start x) 0 := g.trigger
    rw [fires]
    intro j _ u
    change start x j=signal j
    rw [signal]
    split
    · exact q.1 _ (by assumption)
    have a := q.2 j.toNat (by omega)
    rwa [show (0:Int)+↑j.toNat=j by omega] at a

theorem Loaded.spatial (g : Loaded x ms i) (t : Nat) :
    detector.fires (run x t) ↔ ∃k,k≤ms.length ∧ t=anchor k ∧ value ms i k=4 := by
  constructor
  · exact fun h => (g.vertical t).mp (confirmed h)
  rintro ⟨k,q,rfl,e⟩
  have h := g.after q
  rw [e] at h
  rw [anchor,run_add]
  exact h.shows

theorem Loaded.pulse (g : Loaded x ms i) (l : k≤ms.length) :
    run x (mark k) sensor=decide (value ms i k≠4) := by
  rw [show mark k=anchor k+326 by unfold anchor mark;omega,g.hears l _ (Or.inl (by decide))]
  exact (by decide : ∀u : Value,Home.beat (label u) 326=decide (u≠4)) _

theorem Loaded.ends (g : Loaded x ms i) (a : ∀u,u<ms.length → value ms i u≠4)
    (t : Nat) :
    detector.fires (run x t) ↔ t=anchor ms.length ∧ eval ms i=4 := by
  have b : value ms i ms.length=eval ms i := by rw [value,List.take_length]
  rw [g.spatial]
  constructor
  · rintro ⟨k,l,rfl,e⟩
    have z : k=ms.length := Decidable.byContradiction (fun v => a _ (by omega) e)
    rw [z,b] at e
    exact ⟨by rw [z],e⟩
  rintro ⟨rfl,h⟩
  exact ⟨ms.length,Nat.le_refl _,rfl,b.trans h⟩

end Rule30.HiddenTile.Holly.Home.Serial
