import Rule30.CouplerStripeSwitchTowerControl
import Rule30.CouplerStripeQuartetSignalResult

/-! Any permanent agreement at two neighboring positions
would have to align the first departures from period seven.
No relative choice of time origins aligns the resulting exterior. -/
namespace Rule30.WriteChain.Switch.Tower
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

open Carrier (ray)
open Quartet.Signal (Prefix)

variable {x y : Row} {i j a b : Int} {s t d : Nat}

theorem Root.order (h : Root x a) (g : Root y b) (l : a≤i)
    (p : Prefix x y s t i j d) : i-a≤j-b := by
  apply Int.le_of_not_gt
  intro r
  let u := d+1900
  have z := p.west a l
  have v := z (u+7) (by unfold u;omega)
  have f := h.flip (s+u) (by unfold u;omega)
  have e := g.prior.later (t:=t+u) (by unfold u;omega) (j+(a-i)) (by omega)
  rw [←Nat.add_assoc,←Nat.add_assoc t,f,z u (by unfold u;omega),e] at v
  exact (show ∀b : Bool,(!b)≠b by decide) _ v

theorem Root.distance (h : Root x a) (g : Root y b) (l : a≤i) (r : b≤j)
    (p : Prefix x y s t i j d) : i-a=j-b :=
  Int.le_antisymm (h.order g l p) (g.order h r p.symm)

theorem phase (n : Nat) : template (-182-offset n)=22 := by
  have e : address (-182-offset n)=address (-182) := by unfold address offset;omega
  exact (congrArg (column table) e).trans (by decide)

theorem mismatch (s t d : Nat) (h : ∀u,d≤u → bit 22 (s+u)=bit 12 (t+u)) : False := by
  let u := d+(1+7-(s+d)%7)
  have a := h u (by unfold u;omega)
  have b := h (u+3) (by unfold u;omega)
  have e : (s+u)%7=1 := by unfold u;omega
  have f : (s+(u+3))%7=4 := by omega
  have z : bit 12 (t+u)=true := by rw [←a,bit,e];decide
  have w : bit 12 (t+(u+3))=true := by rw [←b,bit,f];decide
  rw [twelve] at z w
  omega

theorem home (k : Nat) : template (-2-offset k)=12 := by
  have e : address (-2-offset k)=address (-2) := by unfold address offset;omega
  exact (congrArg (column table) e).trans (by decide)

theorem displace {k : Nat} (h : Live x (offset k+57)) (n : Nat) (g : Live y (offset n+237))
    (l : offset k+57≤i) (r : offset n+237≤j) (s t d : Nat) :
    ¬Prefix x y s t i j d := by
  intro p
  have e := h.clock.distance g.clock l r p
  have w : -182-offset n≤ -2 := by unfold offset;omega
  have a := west h.seed _ w
  have b := west g.seed (-2-offset k) (by unfold offset;omega)
  rw [phase] at a
  rw [home] at b
  have f : 0≤offset k := by unfold offset;omega
  have v := p.west (-182-offset n) (by omega)
  rw [show j+(-182-offset n-i)= -2-offset k by omega] at v
  apply mismatch s t d
  intro u q
  exact (a (s+u) (Nat.zero_le _)).symm.trans ((v u q).trans (b (t+u) (Nat.zero_le _)))

end Rule30.WriteChain.Switch.Tower
