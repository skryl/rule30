import Rule30.PentaTollEyeOrder

/-! The lamp highs of each slot spell the actual output word
of its input token. Their labels need only the raw turn number
modulo the fixed period. No return hypothesis is used. -/
namespace Rule30.Penta.Toll.Eye
open Pitch (slide strip)
set_option Elab.async false
variable {Q : Type} (u : Station.Driver Q) {x : Row}

theorem labelled (j : Nat) (q : Bool) (i : Nat) (a : Triad.Token Q) :
    u.label (u.D*j+Pitch.whenAt u.c q i a)=a := by
  have g := Pitch.identify u.c 0 j q i a
  rw [Nat.mul_zero,Nat.add_zero,Pitch.issued] at g
  rw [Station.Driver.label,Station.Driver.D,Pitch.letter,g]
  rfl

theorem emitted (e : u.fits x) (j h : Nat) (l : h<u.D) :
    lamp x (u.D*j+h)=true ↔
    ∃i a,(Pitch.emit u.p (phase u x j) (inlet u x j))[i]?=some a ∧
      h=Pitch.whenAt u.c (phase u x j) i a := by
  rw [lamp,u.eyeEcho e j h l,Station.Driver.test,Bool.and_eq_true,Pitch.tests,inlet,names,phase]
  split
  · rename_i g
    simp only [g,true_and,Pitch.emit,Pitch.scheduled]
  rename_i g
  simp [g,Pitch.emit]

theorem dispatch (e : u.fits x) (j : Nat) :
    slide (outlet u x) (u.D*j) u.D=
      Pitch.sheet u.p u.c (phase u x j) (inlet u x j) := by
  suffices z : ∀h,h<(Pitch.sheet u.p u.c (phase u x j) (inlet u x j)).length → ∀a,
      outlet u x (u.D*j+h)=some a ↔
      (Pitch.sheet u.p u.c (phase u x j) (inlet u x j))[h]?=some (some a) by
    have b := Pitch.extSlide z
    rw [Pitch.extent1] at b
    exact b
  intro h l a
  rw [Pitch.extent1] at l
  rw [Pitch.sheetAt,outlet,names]
  constructor
  · intro b
    split at b
    · rename_i g
      obtain ⟨i,w,d,rfl⟩ := (emitted u e _ _ l).mp g
      rw [labelled] at b
      rw [←Option.some.inj b]
      exact ⟨i,d,rfl⟩
    contradiction
  rintro ⟨i,d,rfl⟩
  rw [if_pos ((emitted u e _ _ l).mpr ⟨i,a,d,rfl⟩),labelled]

theorem spelled (e : u.fits x) (j : Nat) :
    sentOut u x (u.D*j) u.D=Pitch.emit u.p (phase u x j) (inlet u x j) := by
  change strip (slide (outlet u x) _ _)=_
  rw [dispatch u e,Pitch.erase1]

theorem continued (x : Row) (j : Nat) :
    Pitch.shift u.p (phase u x j) (inlet u x j)=phase u x (j+1) := by
  rw [phase,Station.Driver.acc,Station.Driver.control,inlet,names,Pitch.shift]
  cases u.contacts x j <;> rfl

theorem sounded (e : u.fits x) (j : Nat) :
    Pitch.alarm u.p (phase u x j) (inlet u x j)=u.eyeFlag x j := by
  rw [Station.Driver.eyeFlag,(u.register e _).1,(u.register e _).2,Station.Driver.alert,
    phase,inlet,names,Pitch.alarm]
  cases u.contacts x j <;> simp

end Rule30.Penta.Toll.Eye
