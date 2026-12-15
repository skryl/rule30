import Rule30.QuickStopStream

/-! One four-cell stationary predicate reports every pulse, even
after the clock has already broken. The first pulse reports one
tick sooner than any later pulse relative to its own arrival. -/
namespace Rule30.Quick.Stop

def alarm : Detector := ⟨0,[false,false,false,true],by decide⟩

theorem fires (x : Row) : alarm.fires x ↔
    x 0=false ∧ x 1=false ∧ x 2=false ∧ x 3=true := by
  constructor
  · intro h
    exact ⟨h ⟨0,by decide⟩,h ⟨1,by decide⟩,h ⟨2,by decide⟩,h ⟨3,by decide⟩⟩
  rintro ⟨a,b,c,d⟩ ⟨j,l⟩
  change j<4 at l
  have u : j=0 ∨ j=1 ∨ j=2 ∨ j=3 := by omega
  rcases u with rfl|rfl|rfl|rfl
  · exact a
  · exact b
  · exact c
  exact d

private theorem table : ∀ m b : Bool, ∀ t : Fin 11, ∀ z : Bool,
    (known m t.val 2 → z=(trace m b 2).testBit t.val) →
    ((drive b t.val).1=false ∧ (trace m b 0).testBit t.val=false ∧
      (trace m b 1).testBit t.val=false ∧ z=true ↔
    b=true ∧ t.val=4+m.toNat) := by decide +kernel

def report (p : Stream) (k : Nat) := 11*k+(4+(memory p k).toNat)

theorem report_bounds (p : Stream) (k : Nat) :
    11*k+4≤report p k ∧ report p k≤11*k+5 := by
  unfold report;cases memory p k <;> simp <;> omega

variable {p : Stream} {x : Row}

theorem Installed.atPhase (h : Installed p x) (k t : Nat) (l : t<11) :
    alarm.fires (run x (11*k+t)) ↔ p k=true ∧ t=4+(memory p k).toNat := by
  rw [fires,h.pin _ _ l,show (1:Int)=1+↑(0:Nat) by decide,
    h.read _ _ _ l (by decide) (Or.inr (Or.inl (by decide))),
    show (2:Int)=1+↑(1:Nat) by decide,
    h.read _ _ _ l (by decide) (Or.inr (Or.inl (by decide)))]
  exact table _ _ ⟨t,l⟩ _ (h.read _ _ 2 l (by decide))

theorem Installed.exact (h : Installed p x) (t : Nat) :
    alarm.fires (run x t) ↔ ∃ k,p k=true ∧ t=report p k := by
  constructor
  · intro a
    rw [show t=11*(t/11)+t%11 by omega,h.atPhase _ _ (by omega)] at a
    exact ⟨t/11,a.1,by unfold report;omega⟩
  rintro ⟨k,v,rfl⟩
  unfold report
  exact (h.atPhase _ _ (by cases memory p k <;> decide)).mpr ⟨v,rfl⟩

theorem Installed.event (h : Installed p x) : alarm.eventually x ↔ ∃ k,p k=true := by
  constructor
  · rintro ⟨t,a⟩
    obtain ⟨k,e,_⟩ := (h.exact t).mp a
    exact ⟨k,e⟩
  rintro ⟨k,e⟩
  exact ⟨_,(h.exact _).mpr ⟨k,e,rfl⟩⟩

def First (p : Stream) (k : Nat) := p k=true ∧ ∀ i<k,p i=false

variable {k : Nat}

theorem First.empty (f : First p k) {j : Nat} (e : j≤k) : memory p j=false := by
  apply Bool.eq_false_iff.mpr
  intro a
  obtain ⟨i,u,v⟩ := (stored p j).mp a
  exact Bool.false_ne_true ((f.2 i (by omega)).symm.trans v)

theorem Installed.first (h : Installed p x) (f : First p k) :
    alarm.fires (run x (11*k+4)) ∧ ∀ t<11*k+4,¬alarm.fires (run x t) := by
  refine ⟨(h.atPhase _ _ (by decide)).mpr ⟨f.1,by rw [f.empty (by omega)];rfl⟩,?_⟩
  intro t l y
  obtain ⟨j,u,e⟩ := (h.exact _).mp y
  have v := report_bounds p j
  exact Bool.false_ne_true ((f.2 j (by omega)).symm.trans u)

end Rule30.Quick.Stop
