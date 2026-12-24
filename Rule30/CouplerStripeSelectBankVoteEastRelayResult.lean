import Rule30.CouplerStripeSelectBankVoteEastRelayTrial
import Rule30.CouplerStripeSelectBankVoteEastRelayPrefix

/-! On every finite eastern input, consecutive selected
transmissions share a losslessly decodable block of answers in
strict time order. Its width can grow along a single trajectory.
The last pair gives two independent physical timing choices. -/
namespace Rule30.WriteChain.Select.Bank.Vote.East.Relay
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

open Carrier (ray Agree)
attribute [local irreducible] Carrier.ray
open Switch.Register (right Shared Cycle)
attribute [local irreducible] Switch.Register.right
open Bridge (Point place)
attribute [local irreducible] Strip.cutoff Strip.lag Strip.required
open Bridge (Before)

structure Linkage (x : Row) (j i : Nat) (w : Span) (p q r : Point) : Prop where
  sender : At x j w i p
  middle : At x j w (i+1) q
  receiver : At x j w (i+2) r
  first : Next x j w p q
  second : Next x j w q r
  overlap : ∀k : Nat,k≤offset w q+1 →
    place p (gap p q+k)=place q k ∧ Bridge.date x j p (gap p q+k)<q.tick ∧
    q.tick<Bridge.date x j q k ∧ Bridge.date x j q (k+2)<r.tick
  actual : Pair x x j i w p q (Bridge.output x j p (last w p q))
    (Bridge.output x j p (last w p q+1))
  signals : ∀a b,∃y,Flow.Patch y x (edge w q) 2 ∧ Archive x y j w i ∧ Pair x y j i w p q a b
  timings : ∀u t,∃y a b,Flow.Patch y x (edge w q) 2 ∧ Archive x y j w i ∧
    Pair x y j i w p q a b ∧
    (Immediate y j q (offset w q) ↔ u=true) ∧ (Immediate y j q (offset w q+1) ↔ t=true)
  forward : ∀y,Shared (Depth.slot q.slot+1) y x → ∀n k : Nat,k<n →
    convert x j p q n (tailWord y j p q) k=Bridge.output y j q k
  backward : ∀y,Shared (Depth.slot q.slot+1) y x → ∀n k : Nat,k<n →
    restore x j p q n (Bridge.output y j q) k=tailWord y j p q k

variable {x : Row} {j i : Nat} {p q r : Point} {w : Span}

theorem link (h : Seed x j) (a : At x j w i p) (u : Next x j w p q) (v : Next x j w q r) :
    Linkage x j i w p q r :=
  ⟨a,.step a u,.step (.step a u) v,u,v,fun _ l => order u.toPass v.toPass l,
    actual h a u,data h a u,control h a u,fun _ s _ _ l => convertCorrect u.grows s j l,
    fun _ s _ _ l => restoreCorrect u.grows s j l⟩

theorem live (h : Seed x j) (w : Span) (i : Nat) :
    ∃p q r,Linkage x j i w p q r := by
  obtain ⟨p,a⟩ := every h w i
  obtain ⟨q,u⟩ := next h (ready a) w
  obtain ⟨r,v⟩ := next h u.ready w
  exact ⟨p,q,r,link h a u v⟩

theorem binary (b : List Bool) (i : Nat) :
    ∃p q r,Linkage (encode b) (b.length+32) i wide p q r ∧ i+11≤offset wide q+2 := by
  obtain ⟨p,q,r,f⟩ := live (East.word b) wide i
  have := depth f.middle
  exact ⟨p,q,r,f,by change i+11≤q.slot+2;omega⟩

end Rule30.WriteChain.Select.Bank.Vote.East.Relay
