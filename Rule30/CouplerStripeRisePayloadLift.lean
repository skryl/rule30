import Rule30.CouplerStripeRisePayloadDifference

/-! Across an alternating ray, differences propagate from its
eastern neighbour to its western one. Each propagation adds the
present half-period plus one to the order of the difference. -/
namespace Rule30.WriteChain.Select.Bank.Vote.Rise.Offset.Stop.Delay.Payload
open Switch.Register (right Shared)
open Switch.Register (Cycle)
open Depth (spot slot)
attribute [local irreducible] Switch.Register.right
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

def col (x : Row) (i : Int) : Column := fun t => right x t i

variable {x : Row} {i : Int} {p m : Nat}

theorem change (h : Opp x i p) (c : Cycle x (i+1) p) (e : ∃m : Nat,p=2^m) :
    delta (col x (i-1)) (p+1)=(fun t => !col x (i+1) t) := by
  funext t
  change (delta (col x (i-1)) p (t+1) ^^ delta (col x (i-1)) p t)=_
  rw [full _ p e,full _ p e]
  unfold col
  rw [←Nat.add_assoc,Switch.Register.advance,Switch.Register.advance,
    show i-1+1=i by omega,show i-1+2=i+1 by omega,h,c.later t (i+1) (Int.le_refl _)]
  exact (show ∀a b d v : Bool,
    (((a ^^ ((!d) || v)) ^^ (b ^^ (d || v))) ^^ (a ^^ b))=(!v) by decide) _ _ _ _

theorem transfer (h : Opp x i p) (c : Cycle x (i+1) p) (e : ∃m : Nat,p=2^m)
    (n : Nat) (l : 0<n) :
    delta (col x (i-1)) (p+1+n)=delta (col x (i+1)) n := by
  rw [iterate,change h c e,invert _ _ l]

theorem period (m : Nat) : ∃n : Nat,Rise.pulse m=2^n := by
  refine ⟨17+m,?_⟩
  rw [Rise.pulse,Pivot.period,Nat.pow_add]

theorem eastern (h : Rank m i) :
    Cycle (Depth.base true) (i+1) (Rise.pulse m) := by
  obtain ⟨k,a,g,rfl⟩ := h
  exact Depth.prefixCycle g.2

theorem limit (h : Rank m i) (k t : Nat)
    (d : delta (col (Depth.base true) (i+1)) k t=true) : k<Rise.pulse m := by
  by_cases b : Rise.pulse m≤k
  · have e := zero (col (Depth.base true) (i+1)) _ (period m)
      (fun u => (eastern h).later u (i+1) (Int.le_refl _)) k b t
    rw [e] at d
    contradiction
  omega

end Rule30.WriteChain.Select.Bank.Vote.Rise.Offset.Stop.Delay.Payload
