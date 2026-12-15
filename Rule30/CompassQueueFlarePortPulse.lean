import Rule30.CompassQueueFlarePortTrace

/-! No external strobe. Two cells of the left exterior qualify the
two live input cells. The physical alarm reads the same fixed word
at every tick, after a fixed propagation delay. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Port

def raw (x : Row) (a : Int) := x (a+9)=false ∧ x (a+10)=false
def phase (x : Row) (a : Int) := x (a-6)=false ∧ x (a-3)=false
def pulse (x : Row) (a : Int) := phase x a ∧ raw x a

def firstPulse (x : Row) (a : Int) (t : Nat) :=
  pulse (run x t) a ∧ ∀ u<t, ¬pulse (run x u) a

variable {x : Row} {a : Int} {n j t : Nat}

private theorem timer : ∀ k : Fin 11,
    ((bit (47+39*↑k.val-6)=false ∧ bit (47+39*↑k.val-3)=false) ↔
      k.val=9) := by decide +kernel

theorem Rest.phase (h : Rest x a) (e : ∀ i<t/11,¬doubleLow x a i) :
    Port.phase (run x t) a ↔ t%11=9 := by
  have g := h.quiet.mpr e
  have u := before (j:=t/11) h.ready (fun i hi => g i (by omega))
  have b := (u.armed.prefix (t%11) (by omega)).1
  rw [←run_add,show 11*(t/11)+t%11=t by omega] at b
  rw [Port.phase,b _ (by omega),b _ (by omega),
    show 47+39*↑(t%11)+(a-6-a)=47+39*↑(t%11)-6 by omega,
    show 47+39*↑(t%11)+(a-3-a)=47+39*↑(t%11)-3 by omega]
  exact timer ⟨t%11,by omega⟩

theorem Rest.pulse (h : Rest x a) (e : ∀ i<t/11,¬doubleLow x a i) :
    Port.pulse (run x t) a ↔ t%11=9 ∧ doubleLow x a (t/11) := by
  rw [Port.pulse,h.phase e]
  by_cases g : t%11=9
  · rw [doubleLow,show 11*(t/11)+9=t by omega]
    rfl
  exact ⟨fun v => False.elim (g v.1),fun v => False.elim (g v.1)⟩

theorem Rest.start (h : Rest x a) (e : firstDouble x a j) :
    firstPulse x a (11*j+9) := by
  constructor
  · rw [h.pulse (fun i hi => e.2 _ (by omega)),
      show (11*j+9)/11=j by omega]
    exact ⟨by omega,e.1⟩
  intro t ht p
  obtain ⟨g,v⟩ := (h.pulse (fun i hi => e.2 _ (by omega))).mp p
  exact e.2 (t/11) (by omega) v

theorem Rest.prior (h : Rest x a) (e : ∀ u<t,¬Port.pulse (run x u) a) :
    ∀ k<t/11, ¬doubleLow x a k := by
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    intro g z
    exact e (11*k+9) (by omega) (h.start ⟨z,fun i hi => ih _ hi (by omega)⟩).1

theorem Rest.firstPulse (h : Rest x a) (t : Nat) :
    Port.firstPulse x a t ↔ ∃ j, firstDouble x a j ∧ t=11*j+9 := by
  constructor
  · intro e
    have g := h.prior e.2
    obtain ⟨r,w⟩ := (h.pulse g).mp e.1
    exact ⟨t/11,⟨w,g⟩,by omega⟩
  rintro ⟨j,v,rfl⟩
  exact h.start v

theorem Rest.delay (h : Rest x (site n)) (s : Nat) :
    Flare.first x s ↔ ∃ t,Port.firstPulse x (site n) t ∧ s=t+31+26*n := by
  rw [h.time]
  constructor
  · rintro ⟨j,b,e⟩
    exact ⟨11*j+9,h.start b,by omega⟩
  rintro ⟨t,b,e⟩
  obtain ⟨j,z,w⟩ := (h.firstPulse _).mp b
  exact ⟨j,z,by omega⟩

theorem Rest.alarm (h : Rest x (site n)) :
    rings x ↔ ∃ t,Port.pulse (run x t) (site n) := by
  rw [h.exact]
  constructor
  · rintro ⟨j,b⟩
    apply Classical.byContradiction
    intro e
    exact h.prior (t:=11*j+11) (fun k _ v => e ⟨k,v⟩) j (by omega) b
  rintro ⟨t,b⟩
  apply Classical.byContradiction
  intro e
  exact e ⟨_,((h.pulse (fun k _ v => e ⟨k,v⟩)).mp b).2⟩

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Port
