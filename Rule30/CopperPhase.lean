import Rule30.CopperCarrier
import Rule30.WatchHeadCanalDiagonalPhase

/-! A common western preparation constrains the possible
coordinates and times of an exact Canal half-line. The criterion
is sharp for equality of the far tails alone. -/
namespace Rule30.Copper
open Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal
open Frontier.Diagonal (bit fieldAt identify same)

def Together (x y : Row) := ∃ a, ∀ i≤a, x i=y i

def phaseKey (d : Int) (T p : Nat) := (d-41*↑T+41*↑p)%533

variable {x y : Row} {d e r s : Int} {T U p q : Nat}

theorem backBit (h : Lower (run x T) d p) {i : Int} (l : i≤d-41*↑T) :
    x i=bit (i-(d-41*↑T+41*↑p)) := by
  let k := (d-41*↑T-i).toNat
  have z := rewound h k
  rw [←fieldAt,show d-41*↑T-↑k=i by unfold k;omega,
    show -↑k-41*↑p=i-(d-41*↑T+41*↑p) by unfold k;omega] at z
  exact z

set_option maxHeartbeats 1200000 in
theorem phase (h : Lower (run x T) d p) (g : Lower (run y U) e q) :
    Together x y ↔ phaseKey d T p=phaseKey e U q := by
  unfold phaseKey
  constructor
  · rintro ⟨a,f⟩
    let b := min a (min (d-41*↑T) (e-41*↑U))
    have z (i : Int) (l : 0≤i) :
        bit (b-(d-41*↑T+41*↑p)-i)=bit (b-(e-41*↑U+41*↑q)-i) := by
      have u : b≤a ∧ b≤d-41*↑T ∧ b≤e-41*↑U := by unfold b;omega
      have dist (u : Int) : b-u-i=b-i-u := by omega
      rw [dist _,dist (e-41*↑U+41*↑q),
        ←backBit h (by omega),←backBit g (by omega),f _ (by omega)]
    have v := identify (p:=b-(d-41*↑T+41*↑p)) (q:=b-(e-41*↑U+41*↑q))
      (by
        intro k _
        refine ⟨z _ (by omega),?_⟩
        have dist (m : Int) : m-40*↑k-1=m-(40*↑k+1) := by omega
        rw [dist,dist]
        exact z _ (by omega))
    omega
  intro a
  refine ⟨min (d-41*↑T) (e-41*↑U),fun i l => ?_⟩
  rw [backBit h (by omega),backBit g (by omega)]
  exact same (by omega)

theorem slots (h : Coupler.Panel (run x T) (port r T))
    (g : Coupler.Panel (run y U) (port s U)) :
    Together x y ↔ (r-40*↑T)%533=(s-40*↑U)%533 := by
  rw [phase h.1 g.1]
  unfold phaseKey port
  omega

theorem interval (h : Coupler.Panel (run x T) (port r T))
    (g : Coupler.Panel (run y U) (port r U)) :
    Together x y ↔ T%533=U%533 := by
  rw [slots h g]
  omega

end Rule30.Copper
