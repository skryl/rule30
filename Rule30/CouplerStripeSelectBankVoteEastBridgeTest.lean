import Rule30.CouplerStripeSelectBankVoteEastBridgeCursor

/-! At a clock test only the cells from the prior guard
cursor to site -1 are needed. Rejected launch attempts require
no search beyond that cursor. -/
namespace Rule30.WriteChain.Select.Bank.Vote.East.Bridge
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

open Switch.Register (right Shared Cycle)
attribute [local irreducible] Switch.Register.right Carrier.ray

def Test (x : Row) (p : Point) (t : Nat) :=
  Clock x t ∧ first p<t ∧
  (∀i : Int,place p 0<i → i<0 → right x t i=false) ∧
  ∃r : Int,frontier x p t<r ∧ r≤place p 0 ∧ right x t r=true

variable {x : Row} {j t n : Nat} {p q : Point}

theorem accepted (h : Seed x j) (a : Hit x j p q n) : Test x p q.tick := by
  have u : Visit x q.tick q.slot q.side := a.receiver
  have z : Depth.spot q.slot q.side=place p n := a.reached
  have y := done (p:=p) (chain h a.sender) (source a) (n+1)
  have l : place p n≤place p 0 := by rw [level,level];omega
  exact ⟨u.tick,source a,fun i e v => u.gap.clear _ (by omega) v,
    place p n,(by have := y.mp a.prior;rw [level] at this ⊢;omega),l,high a⟩

theorem found (h : Seed x j) (a : Ready x p) (f : Test x p t) :
    ∃q n,q.tick=t ∧ Hit x j p q n := by
  obtain ⟨y,b,e,r,v,l,w⟩ := f
  obtain ⟨q,rfl,u⟩ := existsPoint h y
  have g : Visit x q.tick q.slot q.side := u
  have z : marker q<0 := by have := atMarker q;have := g.size;omega
  have m : marker q≤place p 0 := by
    by_cases k : place p 0<marker q
    · have o := e _ k z
      have i : right x q.tick (marker q)=true := g.gap.mark
      rw [i] at o
      contradiction
    omega
  have o : r≤marker q := by
    by_cases k : marker q<r
    · have i := g.gap.clear r k (by have := level p 0;omega)
      rw [w] at i
      contradiction
    omega
  let n := (place p 0-marker q).toNat
  have k : marker q=place p n := by
    have y := level p 0
    rw [level]
    unfold n
    omega
  exact ⟨q,n,rfl,a,u,k,(done (p:=p) (chain h a) b (n+1)).mpr (by have := level p n;rw [level];omega)⟩

theorem iffHit (h : Seed x j) (a : Ready x p) (t : Nat) :
    Test x p t ↔ ∃q n,q.tick=t ∧ Hit x j p q n := by
  refine ⟨found h a,?_⟩
  rintro ⟨q,n,rfl,c⟩
  exact accepted h c

end Rule30.WriteChain.Select.Bank.Vote.East.Bridge
