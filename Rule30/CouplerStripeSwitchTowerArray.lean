import Rule30.CouplerStripeSwitchTowerSingle

/-! A single fixed list of ray addresses works on both initial
rows, even with an arbitrarily remote competing comparison input. -/
namespace Rule30.WriteChain.Switch.Tower
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

open Quartet (Engine)
open Clock (Returns)

def Active (m n : Nat) :=
  let x := compare 0 n
  let y := slow n
  Engine x (ready x 57 m) (tap m) (span m) ∧
  Returns y (tap m+9) 1900 7 ∧
  ∀u,settles x 57 m≤u → Writes x y (tap m) u (2*span m)

theorem activate {m n : Nat} (p : 0<m) (s : tap m<offset n+15) : Active m n := by
  have z := sameTap m n s
  have a := (left n).engine p
  rw [z] at a
  have e := (far n).prior
  refine ⟨a,e.narrow (by omega),?_⟩
  intro u f
  have c : 1900≤u := by
    have y := ((near n).atRank m).2.2.2
    change settles (compare 0 n) 57 m≤u at f
    unfold settles ready at f
    omega
  have b := changes (fixed (left n) p e (by omega) f c)
  simpa only [Changes,Writes,z,Nat.zero_add] using b

theorem ordered {m k : Nat} (p : m≤k) : tap m≤tap k := by
  induction p with
  | refl => exact Int.le_refl _
  | @step j _ ih => exact Int.le_trans ih (Int.le_of_lt (position trigger 57 j))

theorem all (k d : Nat) :
    ∀n,(tap k).toNat+d≤n →
      tap k+↑d<offset n+237 ∧ ∀m,0<m → m≤k → Active m n := by
  intro n a
  refine ⟨by unfold offset;omega,?_⟩
  intro m p l
  have v := ordered l
  exact activate p (by unfold offset;omega)

end Rule30.WriteChain.Switch.Tower
