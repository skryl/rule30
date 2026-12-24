import Rule30.CouplerStripeSelectBankVoteEastCadenceLoad

/-! All previous launches through rank m are the same on
every loaded row. The last n+1 readings can be converted to the
same word. That word chooses the next physical payload. -/
namespace Rule30.WriteChain.Select.Bank.Vote.East.Cadence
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

structure Run (x y z : Row) (j s r m n : Nat) (q : Point) (w : Nat → Bool)
    (k : Nat) (c : Bool) : Prop where
  initial : Load x y j s m n q w (Bridge.output z j q) c
  history : History x y s m
  reads : ∀i : Nat,r≤i → i≤m → ∃p,Read x y j s i n p q
  common : ∀i : Nat,r≤i → i<m → ∃p,Read x y j s i n p q ∧ Code x y j p q ∧
    ∀t : Nat,t≤2*n+5 → Bridge.date y j p (Relay.gap p q+t)<q.tick ∧
      q.tick<Bridge.date y j q t
  answers : ∀t : Nat,t<2*n → Bridge.output y j q t=w t
  first : Index.Winner w (Bridge.output z j q) (2*n) k
  selected : Pick y s (m+1) (destination q k)
  marker : Bridge.marker (destination q k)=place q k
  address : (destination q k).slot=q.slot+1+k/2
  scan : Link y (tick s (m+1)) (destination q k).slot (destination q k).side
  gate : Route.Pass y j q (destination q k)
  equal : Index.Full y (phase q) n ↔ Index.Match w (Bridge.output z j q) (2*n)
  slot : (destination q k).slot=q.slot+1+n ↔ Index.Match w (Bridge.output z j q) (2*n)
  terminal : Index.Match w (Bridge.output z j q) (2*n) →
    Bridge.output y j (destination q k) 0=(!c)
  result : Bridge.output y j (destination q k) 0=
    right y (tick s (m+1)+1) (Depth.slot (destination q k).slot)
  continues : Chain y j (Depth.slot (destination q k).slot) (Bridge.first (destination q k))

variable {x y z : Row} {j s r m n k : Nat} {q : Point} {w : Nat → Bool} {b : Bool}

theorem execute (h : Seed x j) (c : Clock x s) (a : Pick x s m q)
    (v : Room s j r m n) (l : r≤m)
    (f : Bridge.Reference z x q (tick s (m+1)) (2*n))
    (u : Load x y j s m n q w (Bridge.output z j q) b)
    (e : Index.Winner w (Bridge.output z j q) (2*n) k) :
    Run x y z j s r m n q w k b := by
  have d := Flow.outside u.patch
  have g := target h a d f e.range (differences u e)
  have t := pass h c a (room v l) g e.range
  obtain ⟨o,y'⟩ := receiver h a d g t
  have z' := launch h a d g
  refine ⟨u,history h c a d,sequence h c a v u.patch,converts h c a v u.patch,
    fun _ m => values u m,e,g,spot q k,rfl,z',t,correct a z' e,
    (Index.terminal (phase q) e.range).trans (Index.equal e),?_,o,Route.chain h a.ready u.patch _⟩
  intro matchWord
  have f := (Index.equal e).mpr matchWord
  have w' : Depth.slot (destination q k).slot=Index.stop q n := by
    rw [f]
    exact Index.last (phase q) n
  rw [y',w',u.stored]

end Rule30.WriteChain.Select.Bank.Vote.East.Cadence
