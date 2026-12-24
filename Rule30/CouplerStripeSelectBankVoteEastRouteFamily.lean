import Rule30.CouplerStripeSelectBankVoteEastRouteUnique

/-! Four times the launch tick always gives a strictly
deeper slot. Its odd multiples have the same marker, so the
selected subfamily eventually has both handoffs in hand. -/
namespace Rule30.WriteChain.Select.Bank.Vote.East.Route
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

open Switch.Register (right Shared Cycle)
attribute [local irreducible] Switch.Register.right Carrier.ray
open Bridge (Point marker place pair localOr)

variable {x : Row} {j k i : Nat} {p q : Point} {b : Bool}

theorem base (h : Seed x j) (a : Bridge.Ready x p) :
    ∃k b,Visit x (p.tick*4) k b ∧ p.slot<k := by
  change Visit x p.tick p.slot p.side at a
  obtain ⟨r,u,v⟩ := visit h (multiple a.tick 2 (by decide))
  obtain ⟨k,b,f⟩ := visit h (multiple a.tick 4 (by decide))
  rw [Nat.mul_two] at v
  have g := f
  rw [show p.tick*4=p.tick+p.tick+(p.tick+p.tick) by omega] at g
  exact ⟨k,b,f,advances h a v g⟩

theorem later (h : Seed x j) (a : Visit x (p.tick*4) k b) (d : Nat) :
    Visit x (tick p d) k b := by
  rw [tick,show 4*d+1=2*(2*d)+1 by omega]
  exact odd h a _

theorem pattern (h : Seed x j) (a : Bridge.Ready x p) (v : Pass x j p q) :
    ∀d,Visit x (tick p d) q.slot q.side := by
  obtain ⟨k,b,f,_⟩ := base h a
  obtain ⟨d,e⟩ := v.timed
  have r : Visit x q.tick q.slot q.side := v.ready
  rw [e] at r
  obtain ⟨rfl,rfl⟩ := East.fixed h r (later h f d)
  exact later h f

theorem next (h : Seed x j) (a : Bridge.Ready x p) : ∃q,Next x j p q := by
  obtain ⟨k,b,f,l⟩ := base h a
  let n := 2*(k-p.slot-1)+1
  let d := Bridge.date x j p n
  let q : Point := ⟨tick p d,k,b⟩
  have t : d<tick p d := by
    have v := Nat.mul_le_mul_right (4*d+1) (show 1≤p.tick*4 from f.tick.1)
    rw [Nat.one_mul] at v
    unfold tick
    omega
  exact least q.tick ⟨q,⟨later h f d,⟨d,rfl⟩,l,t⟩,rfl⟩

theorem every (h : Seed x j) (i : Nat) : ∃p,At x j i p := by
  induction i with
  | zero =>
    obtain ⟨s,_,g⟩ := bounded h
    obtain ⟨p,rfl,f⟩ := Bridge.existsPoint h g.clock
    exact ⟨p,.start f g⟩
  | succ i ih =>
    obtain ⟨p,a⟩ := ih
    obtain ⟨q,v⟩ := next h (ready a)
    exact ⟨q,.step a v⟩

end Rule30.WriteChain.Select.Bank.Vote.East.Route
