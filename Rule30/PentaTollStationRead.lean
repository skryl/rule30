import Rule30.PentaTollStationSeed

/-! Three continuously armed detectors on the same movie.
None is given the line's schedule or any source state. -/
namespace Rule30.Penta.Toll.Station.Driver
open Rule30.HiddenTile.Holly.Home (period)
set_option Elab.async false
variable {Q : Type} (u : Driver Q)

theorem marked (k : Nat) :
    mark u.cards (u.vals u.physical) (k+1)=true ↔ ∃j,k=u.D*j ∧ u.flag j=true := by
  constructor
  · intro a
    obtain ⟨j,h,e,l⟩ := u.splitTurn (k+1)
    rw [e,u.markAt _ _ _ l] at a
    have g : h=1 := by
      simp only [Bool.and_eq_true,decide_eq_true_eq] at a
      exact a.1.1.1
    refine ⟨j,by omega,?_⟩
    rw [u.indicated]
    rw [g] at a
    simpa only [decide_true,Bool.true_and] using a
  rintro ⟨j,rfl,a⟩
  rw [u.markAt _ _ _ u.wide]
  rw [u.indicated] at a
  simpa only [decide_true,Bool.true_and] using a

theorem reading (t : Nat) :
    plate.fires (u.film t) ↔ ∃j,t=anchor (u.D*j) ∧ u.flag j=true := by
  rw [film,u.valid.plate u.ready]
  constructor
  · rintro ⟨k,rfl,q⟩
    obtain ⟨j,rfl,e⟩ := (u.marked k).mp q
    exact ⟨j,rfl,e⟩
  rintro ⟨j,rfl,e⟩
  exact ⟨_,rfl,(u.marked _).mpr ⟨j,rfl,e⟩⟩

theorem sparseReading (t : Nat) : sparse u.film t ↔ plate.fires (u.film t) := by
  rw [film,u.valid.taps u.ready,u.valid.plate u.ready]

theorem verticalReading (t : Nat) : matchAt u.film t ↔ plate.fires (u.film t) := by
  rw [film,(u.valid.screen u.ready).vertical,u.valid.plate u.ready]
  simp only [data,mark,Mode.marked]

theorem arrives (t : Nat) :
    u.line.voltage u.film t=true ↔
    ∃k,t=period*(u.D*(k+u.N)) ∧ u.film (period*k+8) (-1)=true :=
  u.line.signal _ _

theorem initialRow : u.film 0=u.install := u.line.initial _

theorem rule (t : Nat) (j : Int) :
    u.film (t+1) j=(step (u.film t) j || (decide (j= -1) && u.line.voltage u.film (t+1))) :=
  u.line.tick _ _ _

end Rule30.Penta.Toll.Station.Driver
