import Rule30.CouplerStripeSelectBankVoteEastRouteEarlier

/-! A western edit can skip the deciding pair. Once any
later slot is seen at a tested time, its entire marker reappears
inside the same family with both transfers complete. -/
namespace Rule30.WriteChain.Select.Bank.Vote.East.Route
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

open Switch.Register (right Shared Cycle)
attribute [local irreducible] Switch.Register.right Carrier.ray
open Bridge (Point marker place pair localOr)

variable {x y : Row} {j i : Nat} {p q r : Point}

def Echo (x : Row) (j : Nat) := Cycle x j 1

theorem echo (h : Seed x j) (g : Bridge.Ready x p) (u : Shared (Depth.slot p.slot+1) y x) :
    Echo y j := by
  have a := east g u
  intro i e
  rw [a.after 1 _ (by omega),lastCycle h _ e,a _ (by omega)]

theorem revisit (u : Bridge.Ready y r) (c : Echo y j)
    (w : Nat) : ∃m,w<r.tick*(4*m+1) ∧ Visit y (r.tick*(4*m+1)) r.slot r.side := by
  change Visit y r.tick r.slot r.side at u
  let n := j+2*r.slot
  let m := 2^n*w
  have z : Cycle y (-2*↑r.slot) (2^n) := by
    have f := Switch.Register.Cycle.extend c n
    rw [show (↑j:Int)-↑n= -2*↑r.slot by unfold n;omega,Nat.one_mul] at f
    exact f
  have f : Shared (-2*↑r.slot) (right y (r.tick*(4*m+1))) (right y r.tick) := by
    have e : r.tick*(4*m)=2^n*((r.tick*4)*w) := by
      unfold m
      rw [←Nat.mul_assoc,←Nat.mul_assoc,Nat.mul_comm (r.tick*4) _,Nat.mul_assoc]
    rw [Nat.mul_succ,e,Switch.Register.add]
    exact (z.times _).after _
  have l : w<r.tick*(4*m+1) := by
    have a := Nat.mul_le_mul_right (4*m+1) (show 1≤r.tick from u.tick.1)
    have b := Nat.mul_le_mul_right w (show 1≤2^n from Nat.pow_pos (by decide))
    rw [Nat.one_mul] at a b
    unfold m at *
    omega
  refine ⟨m,l,multiple u.tick _ (by omega),u.size,u.gap.size,?_,?_,?_⟩
  · exact (f _ (Depth.nearSpot _ _).1).trans u.gap.mark
  · intro i v e
    exact (f _ (by have := Depth.nearSpot r.slot r.side;omega)).trans (u.gap.clear _ v e)
  intro b
  have := u.size
  omega

theorem retry (u : Bridge.Ready y r) (c : Echo y j) (l : p.slot<r.slot) (t : Timed p r) :
    ∃q,Next y j p q := by
  obtain ⟨d,e⟩ := t
  obtain ⟨m,z,v⟩ := revisit u c (Bridge.date y j p (pair p r+1))
  let q : Point := ⟨r.tick*(4*m+1),r.slot,r.side⟩
  have b : Timed p q := by
    refine ⟨d*(4*m+1)+m,?_⟩
    change r.tick*(4*m+1)=_
    rw [e,tick,tick,Nat.mul_assoc,Nat.add_mul,Nat.one_mul,Nat.mul_add 4,←Nat.mul_assoc,Nat.add_assoc]
  exact least q.tick ⟨q,⟨v,b,l,z⟩,rfl⟩

end Rule30.WriteChain.Select.Bank.Vote.East.Route
