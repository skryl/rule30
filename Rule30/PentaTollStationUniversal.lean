import Rule30.PentaTollStationCopy

/-! The dilation multiplier is fixed. Only the input length
enters the delay. The rule, pin, and continuously tested alarm
are the same on all instances. This theorem still assumes a
line in addition to ordinary Rule 30. -/
namespace Rule30.Penta.Toll.Station
open DoubleRelay.Bobbin
open Rule30.HiddenTile.Holly.Home (period)
set_option Elab.async false
variable {Q : Type}

theorem Driver.reflection (u : Driver Q) :
    (∃t,plate.fires (u.film t)) ↔ ∃j,u.flag j=true := by
  constructor
  · rintro ⟨t,a⟩
    obtain ⟨j,_,b⟩ := (u.reading t).mp a
    exact ⟨j,b⟩
  rintro ⟨j,a⟩
  exact ⟨_,(u.reading _).mpr ⟨j,rfl,a⟩⟩

theorem Driver.unbounded (u : Driver Q) :
    (∀n,∃t,n≤t ∧ sparse u.film t) ↔ ∃j,u.flag j=true := by
  constructor
  · intro a
    obtain ⟨t,_,e⟩ := a 0
    exact u.reflection.mp ⟨t,(u.sparseReading _).mp e⟩
  intro a n
  have b := (Pitch.repeats (Pitch.actual u.p u.c u.d u.s)).mpr a
  obtain ⟨j,g,e⟩ := b n
  have := Nat.le_mul_of_pos_left j u.pos
  exact ⟨anchor (u.D*j),by unfold anchor period;omega,
    (u.sparseReading _).mpr ((u.reading _).mpr ⟨j,rfl,e⟩)⟩

def machine (p : Two.CM.Table) (σ : Two.CM.State) : Driver (Fin Universal.size) :=
  ⟨Universal.program,Pitch.fixed,Pitch.dummy,Triad.instanceFor p σ⟩

variable (p : Two.CM.Table) (σ : Two.CM.State)

theorem universal :
    (∃t,plate.fires ((machine p σ).film t)) ↔ Two.CM.Terminates p σ :=
  (machine p σ).reflection.trans (Pitch.universal p σ)

theorem recurrent :
    (∀n,∃t,n≤t ∧ sparse (machine p σ).film t) ↔ Two.CM.Terminates p σ :=
  (machine p σ).unbounded.trans (Pitch.universal p σ)

theorem stationary :
    let u := machine p σ
    let f := u.film
    f 0=u.encoding.row [] ∧
    (∀t i,f (t+1) i=(step (f t) i || (decide (i= -1) && u.line.voltage f (t+1)))) ∧
    (∀t,u.line.voltage f t=true ↔ ∃k,t=period*(u.D*(k+u.N)) ∧ f (period*k+8) (-1)=true) ∧
    (∀k,f (period*(u.D*(k+u.N))) (-1)=f (period*k+8) (-1)) ∧
    (∀t,sparse f t ↔ plate.fires (f t)) ∧
    ((∃t,plate.fires (f t)) ↔ Two.CM.Terminates p σ) ∧
    ((∀n,∃t,n≤t ∧ sparse f t) ↔ Two.CM.Terminates p σ) :=
  let u := machine p σ
  ⟨u.initialRow,u.rule,u.arrives,u.copy,u.sparseReading,universal p σ,recurrent p σ⟩

end Rule30.Penta.Toll.Station
