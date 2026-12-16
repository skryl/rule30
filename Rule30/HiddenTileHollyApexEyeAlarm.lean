import Rule30.HiddenTileHollyApexEyeRun

/-! A nine-sample detector on one fixed site, exact from time zero
through every return, with no external clock. Eight highs synchronize
the test. The missing ninth high identifies a latched receipt. -/
namespace Rule30.TagRelay.Apex.Eye
open HiddenTile
open Fixed (tone baseline)
open Rotor.Front.Pair.Compass (bit)

def sync (s : Nat → Bool) (t : Nat) :=
  s (t+19) && s (t+424) && s (t+515) && s (t+617)
def signal (s : Nat → Bool) (t : Nat) :=
  sync s t=true ∧ s (t+1006)=true ∧ s (t+1309)=true ∧
    s (t+1612)=true ∧ s (t+1915)=true ∧ s (t+2115)=false
def alarm (x : Row) (t : Nat) := signal (fun r => run x r sensor) t

private theorem absent (t : Nat) (h : 0<t) : sync baseline t=false := by
  have u : ∀j : Fin 763,0<j.val → sync baseline j.val=false := by decide +kernel
  by_cases a : t<763
  · exact u ⟨t,a⟩ h
  let k := 662+(t-662)%101
  have e (j : Nat) : baseline (t+j)=baseline (k+j) := by
    rw [baseline,baseline,if_neg (by omega),if_neg (by unfold k;omega)]
    exact bit.same (by unfold k;omega)
  rw [sync,e,e,e,e]
  exact u ⟨k,by unfold k;omega⟩ (show 0<k by unfold k;omega)

theorem unique (b : Bool) (t : Nat) (l : 0<t) : sync (tone (phase b)) t=false := by
  by_cases h : t=2096 ∨ t=1691 ∨ t=1600 ∨ t=1498
  · rcases h with rfl|rfl|rfl|rfl <;> cases b <;> decide +kernel
  have e : sync (tone (phase b)) t=sync baseline t := by
    rw [sync,sync,tone,if_neg (by omega),tone,if_neg (by omega),tone,
      if_neg (by omega),tone,if_neg (by omega)]
  exact e.trans (absent t l)

private theorem cover (d : Nat) (a : 1≤d) (b : d≤1837) :
    ∃j,(j=424 ∨ j=515 ∨ j=617 ∨ j=1006 ∨ j=1309 ∨ j=1612 ∨ j=1915) ∧
      d+22≤j ∧ j≤d+423 := by
  by_cases u : d≤402
  · exact ⟨424,by omega⟩
  by_cases v : d≤493
  · exact ⟨515,by omega⟩
  by_cases w : d≤595
  · exact ⟨617,by omega⟩
  by_cases x : d≤984
  · exact ⟨1006,by omega⟩
  by_cases y : d≤1287
  · exact ⟨1309,by omega⟩
  by_cases z : d≤1590
  · exact ⟨1612,by omega⟩
  exact ⟨1915,by omega⟩

variable {x : Row} {b : Bool} {t : Nat}

theorem Armed.blank (g : Armed x b) (l : 22≤t) (u : t≤423) :
    run x t sensor=false := by
  rw [g.hears (by omega),tone,if_neg (by omega)]
  exact (by decide +kernel : ∀i : Fin 424,22≤i.val → baseline i.val=false) ⟨t,by omega⟩ l

theorem Armed.atZero (g : Armed x b) : alarm x 0 ↔ b=true := by
  unfold alarm signal sync
  dsimp
  rw [g.hears (by decide),g.hears (by decide),g.hears (by decide),
    g.hears (by decide),g.hears (by decide),g.hears (by decide),
    g.hears (by decide),g.hears (by decide),g.hears (by decide)]
  cases b <;> decide +kernel

theorem Armed.window (g : Armed x b) (l : t<period) :
    alarm x t ↔ b=true ∧ t=0 := by
  by_cases e : t=0
  · subst t;rw [g.atZero];simp
  refine iff_of_false ?_ (by omega)
  intro a
  by_cases p : t+617≤11116
  · have z := a.1
    rw [sync] at z
    rw [g.hears (by omega),g.hears (by omega),g.hears (by omega),g.hears (by omega)] at z
    exact Bool.noConfusion ((unique b t (by omega)).symm.trans z)
  have u := a.1
  simp only [sync,Bool.and_eq_true] at u
  obtain ⟨j,w,q,r⟩ := cover (period-t) (by omega) (by unfold period;omega)
  have v : run x (t+j) sensor=true := by
    rcases w with rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact u.1.1.2
    · exact u.1.2
    · exact u.2
    · exact a.2.1
    · exact a.2.2.1
    · exact a.2.2.2.1
    exact a.2.2.2.2.1
  rw [show t+j=period+(t+j-period) by omega,run_add,g.next.blank (by omega) (by omega)] at v
  contradiction

theorem shift (x : Row) (k t : Nat) : alarm x (k+t) ↔ alarm (run x k) t := by
  unfold alarm signal sync
  simp only [←run_add,Nat.add_assoc]

theorem rolling (g : Armed x false) (t : Nat) :
    alarm x t ↔ ∃k,t=period*k ∧ ∃j,j<k ∧ observed x j=true := by
  constructor
  · intro w
    have h := Nat.div_add_mod t period
    have l : t%period<period := Nat.mod_lt _ (by decide)
    have a := (shift _ _ _).mp (h.symm ▸ w : alarm x (period*(t/period)+t%period))
    obtain ⟨b,c⟩ := ((visit g _).window l).mp a
    exact ⟨_,by omega,(holds g _).mp b⟩
  rintro ⟨k,rfl,a⟩
  exact (shift x (period*k) 0).mpr <| (visit g k).atZero.mpr ((holds g k).mpr a)

theorem repeated (g : Armed x false) (cutoff : Nat) :
    (∃t,cutoff≤t ∧ alarm x t) ↔ ∃j,observed x j=true := by
  constructor
  · rintro ⟨t,_,w⟩
    obtain ⟨_,_,j,_,h⟩ := (rolling g _).mp w
    exact ⟨j,h⟩
  rintro ⟨j,h⟩
  exact ⟨period*(j+1+cutoff),by unfold period;omega,
    (rolling g _).mpr ⟨_,rfl,j,by omega,h⟩⟩

end Rule30.TagRelay.Apex.Eye
