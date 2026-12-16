import Rule30.PentaTollSwiftRepeatBeat

/-! A stationary listener can accept solely on the spacing of two
successive pulses.  The listener checks the same 33 taps at site
−5590 at every ordinary tick. The gap needs a bounded timer and
does not require a phase origin, even at the start of observation. -/
namespace Rule30.Penta.Toll.Swift.Port
open Rule30.HiddenTile
open Rule30.HiddenTile.Holly.Home (period)
open Rule30.Two.Feedback.Five (State)
set_option Elab.async false

def interval (m : Film) (t : Nat) :=
  pulse m t ∧ pulse m (t+2*period) ∧
  ∀s, t<s → s<t+2*period → ¬pulse m s

variable {m : Film} {v : Nat → State}

theorem Trace.spacing (h : Trace m v) (clean : ∀i,v (2*i+1)≠2) (t : Nat) :
    interval m t ↔ sparse m (t+period+70) := by
  rw [←h.interruption]
  constructor
  · rintro ⟨p,_,none⟩
    obtain ⟨k,rfl,_⟩ := (h.sound t).mp p
    have a : edge m (base k+period) := (h.clock _).mpr
      ⟨k+1,by unfold base period;omega⟩
    refine ⟨a,?_⟩
    apply Bool.eq_false_iff.mpr
    exact fun z => none _ (by unfold period;omega) (by unfold period;omega) ⟨a,z⟩
  intro d
  obtain ⟨k,b⟩ := (h.clock _).mp d.1
  have r : v k=2 := by
    apply Decidable.byContradiction
    intro l
    have e := ((h.sound _).mpr ⟨k,b,l⟩).2
    exact Bool.false_ne_true (d.2.symm.trans e)
  obtain ⟨i,g⟩ : ∃i,k=2*i+2 := by
    refine ⟨(k-2)/2,?_⟩
    have c : k≠2*(k/2)+1 := fun e => clean (k/2) (e ▸ r)
    unfold base period at b
    omega
  refine ⟨(h.sound _).mpr ⟨2*i+1,by unfold base period at *;omega,clean i⟩,
    (h.sound _).mpr ⟨2*(i+1)+1,by unfold base period at *;omega,clean (i+1)⟩,?_⟩
  intro s l u q
  obtain ⟨j,a,e⟩ := (h.sound s).mp q
  have : j=k := by unfold base period at *;omega
  exact e (this.symm ▸ r)

end Rule30.Penta.Toll.Swift.Port
