import Rule30.CouplerStripeSelectBankVoteEastStripWidth
import Rule30.CouplerStripeSelectBankVoteEastRouteResult

/-! At a transfer the first low is no later than the
distance to any high strictly east of the guard at that instant.
The left-moving strip supplies such a high independently of the
rightmost beacon. -/
namespace Rule30.WriteChain.Select.Bank.Vote.East.Strip
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

open Carrier (ray Agree)
attribute [local irreducible] Carrier.ray
open Switch.Register (right Shared Cycle)
attribute [local irreducible] Switch.Register.right
open Bridge (Point place)

variable {x y : Row} {j t d n v : Nat} {p : Point} {i r : Int}

theorem waitBound (a : Flow.First x i t d) (l : i+1<r) (e : right x t r=true) :
    d≤(r-(i+1)).toNat := by
  by_cases b : d≤(r-(i+1)).toNat
  · exact b
  let k := (r-(i+1)-1).toNat
  have f : Flow.Flat x (i+1) t (k+1) true :=
    fun u l => a.waiting u (by unfold k at l;omega)
  have w := Flow.forced f
  rw [show i+1+↑(k+1:Nat)=r by unfold k;omega,e] at w
  contradiction

theorem line (h : Seed x j) (a : Bridge.Ready x p)
    (u : Shared (Depth.slot p.slot+1) y x) (t : Nat)
    (l : Bridge.marker p<r) :
    right y (p.tick+t) r=ray x t (r+2*↑t) := by
  have z := Bridge.atMarker p
  have v : Shared (Bridge.marker p+1) (right y p.tick) x := by
    intro i e
    exact (u.after _ i (by unfold Depth.slot;omega)).trans
      (prefixCycle h (show Visit x p.tick p.slot p.side from a) i e)
  rw [Switch.Register.add,v.after _ _ (by omega),Switch.Register.west]

theorem sourceTime (p : Point) :
    p.tick+p.slot≤Bridge.first p ∧ Bridge.first p≤p.tick+p.slot+4 := by
  unfold Bridge.first Rise.start Flow.begin Depth.finish
  cases p.side <;> simp <;> omega

theorem near (h : Seed x j) (a : Bridge.Ready x p)
    (u : Shared (Depth.slot p.slot+1) y x)
    (l : settle (11+2*v)≤p.slot)
    (b : Bridge.first p≤t) (e : t≤Bridge.first p+v) (n : Nat) :
    ∃r : Int,place p n+1<r ∧ (r-(place p n+1)).toNat≤width (11+2*v)+n ∧ right y t r=true := by
  have f := sourceTime p
  let k := t-p.tick
  have w : p.slot≤k ∧ k≤p.slot+4+v := by unfold k;omega
  obtain ⟨m,g,o,c⟩ := support (edge h) (11+2*v) k (by omega)
  have f' := Bridge.level p n
  have d := Bridge.atMarker p
  refine ⟨↑m-2*↑k,by omega,by omega,?_⟩
  rw [show t=p.tick+k by unfold k;omega,line h a u k (by omega),Int.sub_add_cancel]
  exact c

end Rule30.WriteChain.Select.Bank.Vote.East.Strip
