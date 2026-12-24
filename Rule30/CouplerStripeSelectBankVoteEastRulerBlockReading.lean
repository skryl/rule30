import Rule30.CouplerStripeSelectBankVoteEastRulerBlockCodes
import Rule30.CouplerStripeSelectBankVoteEastRulerBlockCompare
import Rule30.CouplerStripeSelectBankVoteEastRulerBlockCost

/-! Every scan in a block answers on the selected
lines before the following clock. In that scan's own code, the
first mismatch chooses the actual end-of-block marker. -/
namespace Rule30.WriteChain.Select.Bank.Vote.East.Ruler.Block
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

structure Reading (x : Row) (j n s e : Nat) (p : Point) (q : Nat → Point) (b : Nat)
    (r : Point) (m k : Nat) (z : Point) : Prop where
  phase : Phase x s e b r
  start : (atBlock p r m).tick=s*(count e*m+b)
  scan : Link x (atBlock p r m).tick r.slot r.side
  chain : Chain x j (Depth.slot r.slot) (Bridge.first (atBlock p r m))
  delivered : ∀i : Nat,i≤n → Bridge.date x j (atBlock p r m) (index r (q i)+2)<
    (atBlock p r m).tick+s
  finishes : (atBlock p r m).tick+s≤z.tick
  answers : Disagrees (word x j p q r) m k
  decisions : Disagrees (waits x j p q r) m k
  signals : ∀i : Nat,i≤k →
    let f := word x j p q r
    let g := waits x j p q r
    let mark := right x z.tick (Bridge.marker (q i))
    mark=(f m i ^^ reference f i) ∧ mark=(g m i ^^ reference g i)
  hit : k≤n → Bridge.Hit x j (atBlock p r m) z (index r (q k))

variable {x : Row} {j n s e b m k : Nat} {p r z : Point} {q : Nat → Point}

theorem reading (a : Setup x j n s e p q) (h : Seed x j) (d : Phase x s e b r)
    (u : Reads x j p q m k z) :
    Reading x j n s e p q b r m k z := by
  have f := d.codes a.toBase h
  have v := d.repeats a.toBase h m
  have g (i : Nat) : r.slot<(q i).slot :=
    Nat.lt_of_le_of_lt (d.before a.toBase h) (a.toLevels.below h i)
  have t : (atBlock p r m).tick+s≤z.tick := by rw [u.time];exact d.latest a.toBase m
  have y (i : Nat) (l : i≤n) := a.issued h
    (show (atBlock p r m).slot<(q n).slot from g n) l
  refine ⟨d,d.time a.toBase m,launch h v,Bridge.chain h v,y,t,
    actual a.toLevels h u f.answers,actual a.toLevels h u f.decisions,
    fun _ l => ⟨raw a.toLevels h u f.answers l,raw a.toLevels h u f.decisions l⟩,?_⟩
  intro l
  exact ⟨v,u.destination,u.marker.trans (located _ _ (g k)),
    Nat.lt_trans (Flow.increasing ..) (Nat.lt_of_lt_of_le (y k l) t)⟩

end Rule30.WriteChain.Select.Bank.Vote.East.Ruler.Block
