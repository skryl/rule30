import Rule30.PentaTollEyeStock

/-! On one ordinary orbit, every post-initial phase and bit
are two neighboring cells. The fresh bit is precisely the
raw eastern sample from 344 ticks earlier. -/
namespace Rule30.Penta.Toll.Station.Driver
open Rule30.Two.Feedback hiding period
open Rule30.HiddenTile.Holly.Home (period)
set_option Elab.async false
variable {Q : Type} (u : Driver Q) {x : Row}

theorem register (h : u.fits x) (j : Nat) :
    run x (period*(u.D*j)) 4=u.contacts x j ∧
    run x (period*(u.D*j)) 5=u.acc (u.contacts x) j := by
  have a := (u.eyeHeld h j).data
  have b : ∀q b,(Five.packet (Eye.state q b)).testBit 4=b ∧
      (Five.packet (Eye.state q b)).testBit 5=q := by decide +kernel
  exact ⟨(a 4 (by decide)).symm.trans (b _ _).1,(a 5 (by decide)).symm.trans (b _ _).2⟩

theorem delivered (h : u.fits x) (j : Nat) (l : 0<j) :
    run x (period*(u.D*j)) 4=run x (period*(u.D*j)-344) 220 :=
  (u.register h j).1.trans (u.contactTime j l)

theorem carries (h : u.fits x) (j : Nat) :
    run x (period*(u.D*(j+1))) 5=
      xor (run x (period*(u.D*j)) 5) (run x (period*(u.D*j)) 4 && u.control j) := by
  rw [(u.register h _).2,(u.register h _).2,(u.register h _).1,acc]

def eyeFlag (x : Row) (j : Nat) :=
  u.alert j && run x (period*(u.D*j)) 4 && !run x (period*(u.D*j)) 5

theorem eyeReport (h : u.fits x) (k : Nat) :
    Eye.sent u.eyeProgram (u.vals (u.contacts x)) k=2 ↔
      ∃j,k=u.D*j ∧ u.eyeFlag x j=true := by
  rw [u.eyeMark]
  constructor
  · intro a
    obtain ⟨j,r,e,l⟩ := u.splitTurn (k+1)
    rw [e,u.markAt _ _ _ l] at a
    have g : r=1 := by
      simp only [Bool.and_eq_true,decide_eq_true_eq] at a
      exact a.1.1.1
    refine ⟨j,by omega,?_⟩
    rw [eyeFlag,(u.register h j).1,(u.register h j).2]
    rw [g] at a
    simpa only [decide_true,Bool.true_and] using a
  rintro ⟨j,rfl,a⟩
  rw [u.markAt _ _ _ u.wide]
  rw [eyeFlag,(u.register h j).1,(u.register h j).2] at a
  simpa only [decide_true,Bool.true_and] using a

theorem realAlarm (h : u.fits x) (t : Nat) :
    plate.fires (run x t) ↔ ∃j,t=anchor (u.D*j) ∧ u.eyeFlag x j=true := by
  rw [(u.eyeWatch h).spatial]
  constructor
  · rintro ⟨k,rfl,q⟩
    obtain ⟨j,rfl,e⟩ := (u.eyeReport h k).mp q
    exact ⟨j,rfl,e⟩
  rintro ⟨j,rfl,e⟩
  exact ⟨_,rfl,(u.eyeReport h _).mpr ⟨j,rfl,e⟩⟩

theorem every (h : u.fits x) (t : Nat) :
    (sparse (run x) t ↔ plate.fires (run x t)) ∧
    (matchAt (run x) t ↔ plate.fires (run x t)) := by
  have a := u.eyeWatch h
  exact ⟨(a.taps t).trans (a.spatial t).symm,(a.vertical t).trans (a.spatial t).symm⟩

end Rule30.Penta.Toll.Station.Driver
