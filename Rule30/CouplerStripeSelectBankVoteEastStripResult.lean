import Rule30.CouplerStripeSelectBankVoteEastStripLag

/-! Every fixed number of transfers is complete before the
next selection at all sufficiently late steps. The bound covers
all western inputs at once, including arbitrary infinite tails. -/
namespace Rule30.WriteChain.Select.Bank.Vote.East.Strip
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

open Carrier (ray Agree)
attribute [local irreducible] Carrier.ray
open Switch.Register (right Shared Cycle)
attribute [local irreducible] Switch.Register.right
open Bridge (Point place)

attribute [local irreducible] lag required width settle cutoff

variable {x y : Row} {n i j : Nat} {p q : Point}

theorem room (v : Route.Timed p q) : p.tick*4≤q.tick := by
  obtain ⟨d,e⟩ := v
  rw [e,Route.tick,Nat.mul_succ (p.tick*4) (4*d)]
  omega

theorem prior (h : Seed x j) (a : Route.At x j i p)
    (u : Shared (Depth.slot p.slot+1) y x) (l : cutoff n≤i) (t : Route.Timed p q) :
    Bridge.date y j p n<q.tick := by
  have z := Route.grows a
  have v := early h (Route.ready a) u (by omega : cutoff n≤p.slot)
  have b := room t
  omega

theorem uniform (h : Seed x j) (a : Route.At x j i p) (l : cutoff n≤i) :
    ∀y,Shared (Depth.slot p.slot+1) y x →
    Link y p.tick p.slot p.side ∧
    Bridge.date y j p n≤Bridge.first p+lag n ∧
    (∀r : Nat,r≤n → Bridge.date y j p r<p.tick*3) ∧
    (∀q,Route.Timed p q → Bridge.date y j p n<q.tick) := by
  intro y u
  have g := Route.ready a
  have f : cutoff n≤p.slot := Nat.le_trans l (Nat.le_trans (by omega) (Route.grows a))
  have b : required n≤p.slot := by unfold cutoff at f;omega
  exact ⟨Route.origin h g u,bounded h g u b,fun _ v =>
    Nat.lt_of_le_of_lt (Bridge.monotone y j p v) (early h g u f),fun _ t => prior h a u l t⟩

theorem binary (w : List Bool) (n i : Nat) (l : cutoff n≤i) :
    let x := encode w
    let j := w.length+32
    ∃p q,Route.At x j i p ∧ Route.Next x j p q ∧
      ∀y,Shared (Depth.slot p.slot+1) y x →
      Link y p.tick p.slot p.side ∧ Bridge.date y j p n≤Bridge.first p+lag n ∧
      (∀r : Nat,r≤n → Bridge.date y j p r<p.tick*3) ∧
      (∀q,Route.Timed p q → Bridge.date y j p n<q.tick) := by
  obtain ⟨p,a⟩ := Route.every (East.word w) i
  obtain ⟨q,v⟩ := Route.next (East.word w) (Route.ready a)
  exact ⟨p,q,a,v,uniform (East.word w) a l⟩

end Rule30.WriteChain.Select.Bank.Vote.East.Strip
