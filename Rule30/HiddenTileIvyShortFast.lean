import Rule30.HiddenTileIvyShortOptimal

/-! One-period decision for the XOR loop when the second input is zero. -/
namespace Rule30.HiddenTile.Ivy.Short
open Willow (Slot older)
open Twig (rhythm state)
open Rotor.Front.Pair.Compass (bit)

variable {x : Row} {i : Slot} {t u q k d : Nat}

/-- Current and next reading 194945 ticks apart, plus a discriminator
three ticks after the first. -/
def quick (r : Nat → Row) (t : Nat) :=
  r (t+3) 0=true ∧ r t 0≠r (t+period) 0

theorem quickAt (g : Ready x rhythm i) (k u : Nat) (l : u<period) :
    quick (run x) (period*k+u) ↔
      u=24483 ∧ Willow.newer (state rhythm 0 i k)=true := by
  have c : Clock (run x) (state rhythm 0 i) := Ready.clock (m:=Twig.rotate) g
  have b := c k (k+1) u l
  have r : state rhythm 0 i (k+1)=Twig.rotate (state rhythm 0 i k) := rfl
  rw [quick,show period*k+u+period=period*(k+1)+u by unfold period;omega,b,r]
  by_cases a : u=24483
  · subst u
    rw [show period*k+24483+3=period*k+gate+34 by unfold gate;omega,g.waveAt _ _ (by decide)]
    generalize state rhythm 0 i k=z
    unfold differs
    decide +revert
  by_cases a' : u=24517
  · subst u
    rw [show period*k+24517+3=period*k+gate+68 by unfold gate;omega,g.waveAt _ _ (by decide)]
    generalize state rhythm 0 i k=z
    unfold differs
    decide +revert
  have e : ∀z : Slot,(z==0)=(Twig.rotate z==0) := by decide +kernel
  simp [differs,a,a',e (state rhythm 0 i k)]


theorem quickDecode (g : Ready x rhythm i) (n : Willow.newer i=false) (t : Nat) :
    quick (run x) t ↔ Mark x 0 219428 t := by
  constructor
  · intro e
    let k := t/period
    have a := quickAt g k (t%period) (Nat.mod_lt _ (by decide))
    rw [show period*k+t%period=t by exact Nat.div_add_mod t _] at a
    obtain ⟨p,b⟩ := a.mp e
    have v : period*k+t%period=t := Nat.div_add_mod t _
    generalize k=j at v b
    cases j with
    | zero => simp [state,n] at b
    | succ j =>
      refine ⟨j,by unfold period at *;omega,?_⟩
      rw [g.read]
      have e : ∀z : Slot,Willow.newer (Twig.rotate z)=older z := by decide
      exact (e _).symm.trans b
  rintro ⟨k,h,m⟩
  rw [show t=period*(k+1)+24483 by unfold period at *;omega,quickAt g _ _ (by decide)]
  have e : ∀z : Slot,Willow.newer (Twig.rotate z)=older z := by decide
  exact ⟨rfl,(e _).trans ((g.read _).mp m)⟩

end Rule30.HiddenTile.Ivy.Short
