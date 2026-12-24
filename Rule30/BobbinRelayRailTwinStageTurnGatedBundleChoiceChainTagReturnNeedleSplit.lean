import Rule30.BobbinRelayRailTwinStageTurnGatedBundleChoiceChainTagReturnNeedleLag
import Rule30.BobbinRelayRailTwinStageTurnGatedBundleChoiceChainTagReturnNeedlePivot

/-!
The second contact uses a bounded phase and the physically measured
width. The proof factors the two large marker indices into one common
period count plus finite offsets.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice
open RingScan Carry Shadow.Control Counter Growth
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 32000000

namespace Chain

namespace Tag

namespace Return
open Flow

namespace Needle
open Flow.Paths

variable {G D k a q s j : Nat} {p : CTS.Program} {x : Row}
  {r : Fin p.size} {b c : Bool} {w v : List Bool}

def power (D s j : Nat) := (s/D+j)/2-1

structure Split (G D k a q s j : Nat) : Prop where
  positive : 0<G
  base : 2≤D
  bounded : s<2*D
  lag : j≤G
  groupAt : k=2*D*q+s
  head : k/D=2*q+s/D
  operand : k/D+j=2*(a+1)
  appends : a=q+power D s j

theorem split (u : 0<G) (d : 2≤D) (t : 0<j) (l : j≤G)
    (e : k/D+j=2*(a+1)) : Split G D k a (k/(2*D)) (k%(2*D)) j := by
  have g := Nat.mod_add_div k (2*D)
  have y : k/D=2*(k/(2*D))+(k%(2*D))/D := by
    have z : k%(2*D)+D*(2*(k/(2*D)))=k := by rw [←Nat.mul_assoc D 2,Nat.mul_comm D 2];exact g
    have v := Nat.add_mul_div_left (k%(2*D)) (2*(k/(2*D))) (show 0<D by omega)
    rw [z] at v
    omega
  refine ⟨u,d,Nat.mod_lt _ (by omega),l,by omega,y,e,?_⟩
  have align (a q s j : Nat) (b : 0<j) (e : 2*q+s+j=2*(a+1)) :
      a=q+((s+j)/2-1) := by omega
  rw [y] at e
  exact align _ _ _ _ t e

theorem served (h : Live x p w.length r b w)
    (e : (CTS.next (p:=p) ⟨r,b::w⟩).tape=c::v)
    (m : Marks x p (range p w.length) k a) :
    let G := range p w.length
    let D := radix p
    let j := command p w.length (k%width p)+1
    paced x G D k a j ∧ Split G D k a (k/(2*D)) (k%(2*D)) j := by
  obtain ⟨rfl,rfl⟩ := agrees (emits h e) m
  have u := (selected (p:=p) r b w c v e).2.2
  rw [Nat.add_assoc] at u
  have q := rear (legal p w.length) (wide p) h u
  have d : 2≤radix p := by have l := p.positive;unfold radix;omega
  exact ⟨q,split (positive p w.length) d (Nat.succ_pos _) q.1 u⟩

theorem high (h : Split G D k a q s j) : s/D≤1 := by
  have v := h.bounded
  have d := h.base
  exact Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul (by omega)).mpr v)

end Needle

end Return

end Tag

end Chain

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice
