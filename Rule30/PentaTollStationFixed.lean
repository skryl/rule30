import Rule30.PentaTollStationSpread

/-! A single dilation multiplier, delay, and stationary pin.
The only instance-dependent data will be a finite preload on
the line. The first slot is always blank. -/
namespace Rule30.Penta.Toll.Station
open DoubleRelay.Bobbin
open Rule30.HiddenTile.Holly.Home (period)
set_option Elab.async false

def initialMask (D : Nat) (z : Nat → Bool) (t : Nat) : Bool :=
  decide (t%(period*D)=0) && z (t/(period*D))

theorem initialMask_iff (D : Nat) (h : 0<D) (z : Nat → Bool) (t : Nat) :
    initialMask D z t=true ↔ ∃j,t=period*(D*j) ∧ z j=true := by
  have a := Nat.mul_pos (show 0<period by unfold period;decide) h
  rw [initialMask,Bool.and_eq_true,decide_eq_true_eq]
  constructor
  · rintro ⟨q,b⟩
    have e := Nat.mod_add_div t (period*D)
    rw [q,Nat.zero_add,Nat.mul_assoc] at e
    exact ⟨_,e.symm,b⟩
  rintro ⟨j,rfl,b⟩
  rw [←Nat.mul_assoc,Nat.mul_mod_right,Nat.mul_div_cancel_left _ a]
  exact ⟨rfl,b⟩

def cable : Line := Driver.commonLine Pitch.fixed

variable (p : Two.CM.Table) (σ : Two.CM.State)

def lifted : Nat → Bool := (machine p σ).preload

theorem constant : (machine p σ).shared=cable := rfl

theorem low {Q : Type} (u : Driver Q) : u.preload 0=false := by
  have h : 0<u.N := u.line.delay
  simp [Driver.preload,Nat.ne_of_gt h]

theorem startsLow : lifted p σ 0=false := low _

theorem finite : ∀j,2*(machine p σ).N≤j → lifted p σ j=false :=
  (machine p σ).past

end Rule30.Penta.Toll.Station
