import Rule30.PentaTollEyeRoute

/-! The remaining raw delivery condition suffices. In particular
there are no additional tests for the alarm between deliveries. -/
namespace Rule30.Penta.Toll.Station.Driver
open Rule30.HiddenTile.Holly.Home (period)
set_option Elab.async false
variable {Q : Type} (u : Driver Q) {x : Row} (h : u.fits x) (g : u.Routes x)
include h g

theorem underRoute (t : Nat) :
    plate.fires (run x t) ↔ ∃j,t=anchor (u.D*u.embed j) ∧ u.flag j=true := by
  have eq (j) : u.eyeFlag x j=true ↔ ∃i,j=u.embed i ∧ u.flag i=true := by
    rw [eyeFlag,(u.register h j).1,(u.register h j).2,(u.criterion h).mp g]
    exact u.headline j
  rw [u.realAlarm h]
  constructor
  · rintro ⟨j,rfl,q⟩
    obtain ⟨i,rfl,e⟩ := (eq j).mp q
    exact ⟨i,rfl,e⟩
  rintro ⟨i,rfl,e⟩
  exact ⟨_,rfl,(eq _).mpr ⟨i,rfl,e⟩⟩

theorem existsAlarm :
    (∃t,plate.fires (run x t)) ↔ ∃j,u.flag j=true := by
  constructor
  · rintro ⟨t,a⟩
    obtain ⟨j,_,b⟩ := (u.underRoute h g t).mp a
    exact ⟨j,b⟩
  rintro ⟨j,a⟩
  exact ⟨_,(u.underRoute h g _).mpr ⟨j,rfl,a⟩⟩

theorem eyeLate :
    (∀n,∃t,n≤t ∧ sparse (run x) t) ↔ ∃j,u.flag j=true := by
  constructor
  · intro a
    obtain ⟨t,_,e⟩ := a 0
    exact (u.existsAlarm h g).mp ⟨t,((u.every h _).1).mp e⟩
  intro a n
  have b := (Pitch.repeats (Pitch.actual u.p u.c u.d u.s)).mpr a
  obtain ⟨j,r,e⟩ := b n
  have := Nat.le_mul_of_pos_left (u.embed j) u.pos
  have := u.lower j
  exact ⟨anchor (u.D*u.embed j),by unfold anchor period;omega,
    ((u.every h _).1).mpr ((u.underRoute h g _).mpr ⟨j,rfl,e⟩)⟩

omit h g in
theorem sameWest (s : Two.Config Q) : u.western={u with s:=s}.western := rfl

end Rule30.Penta.Toll.Station.Driver
