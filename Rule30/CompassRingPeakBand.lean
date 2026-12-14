import Rule30.CompassRingPeak

/-!
The residue jump across two consecutive records exposes the class
of the earlier record, without keeping the elapsed time.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Ring.Peak
open HeadPilot (q live)

def hue (x : Row) (t : Nat) := HeadPilot.marker (q.after x t)
def jump (x : Row) (t u : Nat) := (hue x u+13-hue x t)%13
def usable (d : Nat) := d=1 ∨ d=3 ∨ d=9
def selected (x : Row) (t u : Nat) := Link x t u ∧ usable (jump x t u)

theorem color (s t : Nat) : hue (live s) t=(s+t)%13 := by
  rw [hue,advance,HeadPilot.read]

theorem subtract (s t d : Nat) : jump (live s) t (t+d)=d%13 := by
  rw [jump,color,color]
  omega

theorem revolving (k : Nat) : (2^k:Nat)%13=2^(k%12)%13 := by
  induction k using Nat.strongRecOn with
  | ind k ih =>
    by_cases z : k<12
    · rw [Nat.mod_eq_of_lt z]
    have u := ih (k-12) (by omega)
    rw [show k=k-12+12 by omega, Nat.pow_add,show (k-12+12)%12=(k-12)%12 by omega]
    omega

theorem useful (k : Nat) : usable (2^k%13) ↔ 4∣k := by
  have a : ∀ v : Fin 12, usable (2^v.val%13) ↔ 4∣v.val := by
    unfold usable
    decide +kernel
  rw [revolving,a ⟨k%12,Nat.mod_lt _ (by decide)⟩]
  dsimp
  omega

theorem band {s t u : Nat} (h : 0<s) :
    selected (live s) t u ↔ ∃ j, level (s+t)=4*j ∧ t<scale j ∧ u=t+scale j := by
  rw [selected,pair_iff h]
  constructor
  · rintro ⟨⟨b,rfl⟩,c⟩
    rw [subtract,gap,useful] at c
    obtain ⟨j,e⟩ := c
    rw [gap,e] at b ⊢
    exact ⟨j,rfl,b,rfl⟩
  rintro ⟨j,e,b,rfl⟩
  rw [gap,e,subtract,scale,useful]
  exact ⟨⟨b,rfl⟩,Nat.dvd_mul_right ..⟩

end Rule30.Rotor.Front.Pair.Compass.Ring.Peak
