import Rule30.CouplerStripeSelectBankVoteEastIndexGap

/-! A first disagreement in any earlier answer word
forces the first selected address, including its side. This law
applies directly to arbitrary western half-lines. -/
namespace Rule30.WriteChain.Select.Bank.Vote.East.Index
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

open Carrier (ray Agree)
attribute [local irreducible] Carrier.ray
open Switch.Register (right Shared Cycle)
attribute [local irreducible] Switch.Register.right
open Bridge (Point place)
attribute [local irreducible] Strip.cutoff Strip.lag Strip.required

variable {x y z : Row} {i j n k : Nat} {p : Point}

theorem signal (h : Seed x j) (a : Bridge.Ready x p)
    (u : Shared (Depth.slot p.slot+1) y x)
    (f : Bridge.Reference z x p (p.tick*4) (2*n))
    (l : k≤2*n) (d : Bridge.Diff y z j p k) :
    Bridge.Ready y (target p k) := by
  have v : Bridge.Reference z y p (p.tick*4) (2*n) :=
    ⟨fun r e => (f.1 r e).trans (u r e).symm,f.2⟩
  obtain ⟨b,e⟩ := (Bridge.difference v j l).mp d
  exact scan h a u b e

theorem choose (h : Seed x j) (a : Route.At x j i p)
    (u : Shared (Depth.slot p.slot+1) y x)
    (l : Strip.cutoff (2*n+1)≤i)
    (b : k≤2*n) (v : Bridge.Ready y (target p k)) :
    Route.Next y j p (target p k) := by
  have g := Strip.prior h a u l (timed p k)
  have q : Bridge.pair p (target p k)+1≤2*n+1 := by rw [pair];omega
  refine ⟨⟨v,timed p k,grows p k,Nat.lt_of_le_of_lt (Bridge.monotone y j p q) g⟩,?_⟩
  exact fun _ r => Strip.room r.timed

theorem decode (h : Seed x j) (a : Route.At x j i p)
    (u : Shared (Depth.slot p.slot+1) y x)
    (l : Strip.cutoff (2*n+1)≤i)
    (f : Bridge.Reference z x p (p.tick*4) (2*n))
    (b : k≤2*n) (d : Bridge.Diff y z j p k) :
    Route.Archive x y j i ∧ Route.Next y j p (target p k) ∧
    Route.At y j (i+1) (target p k) := by
  have v := choose h a u l b (signal h (Route.ready a) u f b d)
  exact ⟨Route.archive h a u,v,.step (Route.stable h a u) v⟩

end Rule30.WriteChain.Select.Bank.Vote.East.Index
