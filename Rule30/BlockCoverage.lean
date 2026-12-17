import Rule30.BlockSwitch

namespace Rule30.BlockCut
open Arithmetic Ruler

variable {L : Row → Prop} {s : Palette} {r : Survey}

def Reach (L : Row → Prop) (a : Int) :=
  ∀ n v, ∃ x, L x ∧ Agree n (strip x a 0) v

/-- Start when the edge is one sampling interval short of the cut. -/
theorem launch {p r : Nat} {a b : Int} (hp : 0<p) (far : a+↑(2*p*r)<b) :
    ∃ n u : Nat, r ≤ p*n ∧ u < 2*p ∧ b-2*↑(p*n) = a+1+↑u := by
  let d := (b-a-1).toNat
  have e : 2*p*r ≤ d := by unfold d;omega
  have pos : 0<2*p := by omega
  have l := (Nat.le_div_iff_mul_le pos).mpr
    (show r*(2*p)≤d from Nat.mul_comm r _ ▸ e)
  refine ⟨d/(2*p),d%(2*p),Nat.le_trans l (Nat.le_mul_of_pos_left _ hp),Nat.mod_lt _ pos,?_⟩
  have eq := Nat.mod_add_div d (2*p)
  rw [Nat.mul_assoc] at eq
  have z : (d:Int) = b-a-1 := by unfold d;omega
  omega

theorem coverage (positive : 0<r.clock) (nonempty : 0<s.width)
    (p : s.verify=true) (hc : r.check s=true) (l : L empty) (cl : Closed L r.clock)
    {x : Row} {a b : Int} (ok : L x) (e : Center.Edge x b) (h : Splice L a)
    (far : a+↑(2*r.clock*(s.wait*s.width)) < b) : Reach L a := by
  obtain ⟨n,u,k,lt,j⟩ := launch positive far
  obtain ⟨v,vs,hv⟩ := Palette.mature p e nonempty k
  have t := from_edge e hv j
  have main := Survey.switches hc h l cl (cl.after ok n) lt vs t
  exact all_west ⟨empty,l⟩ main

end Rule30.BlockCut
