import Rule30.CompassDuoPath

/-!
Axle lifts and drops always have two walkers strictly above zero,
even at the handoffs. The same two divisibility gates still use
only the finite remainder.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Duo

open Queue (budget)
open Axle (large small raise lower Raise Lower)

def pair (x y : Int) : Bank := ⟨x,y,0⟩
def stored (F V : Nat) := pair (large F) (small V)
def main (x : Int) : Bank := ⟨x,0,3*x⟩

variable {d F V t : Nat} {a b : Int}

theorem lift (d : Nat) (h : 0<V) (l : 8*V≤F) :
    Path d (stored F (8*V)) (28*F) (stored (8*F) V) := by
  let r : Bank := ⟨196*↑F-112*↑V,0,392*↑V⟩
  let s : Bank := ⟨0,1568*↑F-896*↑V,392*↑V⟩
  have i : Path d (stored F (8*V)) (8*V) r := by
    refine .leg ⟨-14,-392,49⟩ (by apply normal <;> decide) ?_ ?_
    · intro k q
      simp only [safe,away,shift,stored,pair,large,small]
      omega
    simp only [r,shift,stored,pair,large,small,Bank.mk.injEq]
    omega
  have j : Path d r (28*F-16*V) s := by
    refine .leg ⟨-7,56,0⟩ (by apply normal <;> decide) ?_ ?_
    · intro k q
      simp only [safe,away,shift,r]
      omega
    simp only [r,s,shift,Bank.mk.injEq]
    omega
  have k : Path d s (8*V) (stored (8*F) V).swap := by
    refine .leg ⟨49,112,-49⟩ (by apply normal <;> decide) ?_ ?_
    · intro k q
      simp only [safe,away,shift,s]
      omega
    simp only [s,shift,stored,pair,large,small,Bank.swap,Bank.mk.injEq]
    omega
  exact (i.thenDo j).trans k.swap (by omega)

theorem drop (d : Nat) (h : 0<V) (l : 0<F) :
    Path d (stored (8*F) V) (28*F+49*V) (stored F (8*V)) := by
  let r : Bank := ⟨0,392*↑V,196*↑F⟩
  have i : Path d (stored (8*F) V) (28*F) r := by
    refine .leg ⟨-56,0,7⟩ (by apply normal <;> decide) ?_ ?_
    · intro k q
      simp only [safe,away,shift,stored,pair,large,small]
      omega
    simp only [r,shift,stored,pair,large,small,Bank.mk.injEq]
    omega
  have j : Path d r (49*V) ⟨small (8*V),0,large F⟩ := by
    refine .leg ⟨64,-8,0⟩ (by apply normal <;> decide) ?_ ?_
    · intro k q
      simp only [safe,away,shift,r]
      omega
    simp only [r,shift,large,small,Bank.mk.injEq]
    omega
  exact i.thenDo j.turn

theorem fractional (d : Nat) (x c : Int) (h : c=392 ∨ c=196) :
    Axle.gate (budget d 1) c x ↔ Axle.gate (budget d 1) c (-((-x)%Axle.denominator d)) := by
  have u : c*↑(budget d 1)*2 ∣ Axle.denominator d := by
    rcases h with rfl|rfl
    · exact Int.dvd_refl _
    exact ⟨2,by unfold Axle.denominator;omega⟩
  rw [Axle.gate,Axle.gate,←Int.dvd_iff_emod_eq_zero,←Int.dvd_iff_emod_eq_zero,
    Int.dvd_neg,Int.dvd_iff_emod_eq_zero,Int.dvd_iff_emod_eq_zero,Int.emod_emod_of_dvd (-x) u,←Int.dvd_iff_emod_eq_zero,←Int.dvd_iff_emod_eq_zero,Int.dvd_neg]

end Rule30.Rotor.Front.Pair.Compass.Duo
