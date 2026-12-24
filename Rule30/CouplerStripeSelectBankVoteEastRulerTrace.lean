import Rule30.CouplerStripeSelectBankVoteEastRulerGate
import Rule30.CouplerStripeSelectBankVoteEastRulerWindow

/-! The comparison and write occur on a single
trajectory. A fixed spacing suffices for all n-bit words and
all subsequent occurrences of each word. -/
namespace Rule30.WriteChain.Select.Bank.Vote.East.Ruler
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

structure Round (x : Row) (j n : Nat) (p : Point) (q : Nat → Point)
    (m k : Nat) (r : Point) : Prop extends Reads x j p q m k r where
  sourceScan : Link x (send p m).tick p.slot p.side
  sourceChain : Chain x j (Depth.slot p.slot) (Bridge.first (send p m))
  receiverScan : Link x r.tick r.slot r.side
  receiverChain : Chain x j (Depth.slot r.slot) (Bridge.first r)
  early : ∀l : Nat,l≤index p (q n)+5 → Bridge.date x j (send p m) l<r.tick
  live : ∀i : Nat,i<n → Bridge.date x j (send p m) (index p (q i)+2)<r.tick
  gate : ∀i : Nat,i≤k →
    let f := answers x j p q
    let g := flags x j p q
    let mark := right x r.tick (Bridge.marker (q i))
    mark=(f m i ^^ reference f i) ∧ mark=(g m i ^^ reference g i)
  settled : k≤n → Bridge.Hit x j (send p m) r (index p (q k))
  decision : Index.priority (answers x j p q m) (reference (answers x j p q)) n=min k n
  response : Index.priority (flags x j p q m) (reference (flags x j p q)) n=min k n
  written : Bridge.output x j r 0=right x (r.tick+1) (Depth.slot r.slot)
  nextLaunch : r.tick<(send p (m+1)).tick

variable {x : Row} {j n m i k : Nat} {p r : Point} {q : Nat → Point}

theorem complete (a : Window x j n p q) (h : Seed x j) (u : Reads x j p q m k r) :
    Round x j n p q m k r := by
  have e (l : Nat) (b : l≤index p (q n)+5) : Bridge.date x j (send p m) l<r.tick := by
    rw [u.time]
    exact a.ready m b
  obtain ⟨d,y⟩ := u.active h
  refine ⟨u,launch h u.source,Bridge.chain h u.source,d,y,e,?_,fun _ => u.gate h a.toLevels,
    ?_,u.word.priority n,u.timing.priority n,u.write h,?_⟩
  · intro i b
    have := a.toLevels.ordered h b
    exact e _ (by omega)
  · intro b
    have := a.toLevels.width h b
    exact ⟨u.source,u.destination,u.marker.trans (a.toLevels.place h k),e _ (by omega)⟩
  have v : Visit x p.tick p.slot p.side := a.start
  have := v.tick.1
  rw [u.time,arrival_time,shifted,Nat.mul_one]
  omega

end Rule30.WriteChain.Select.Bank.Vote.East.Ruler
