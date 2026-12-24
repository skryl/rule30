import Rule30.CouplerStripeSelectBankVoteEastCadenceGate

/-! One initial cell per chosen answer, a final opposite
answer and one independent data site. The live word is specified
on the last reading, after any number of previous readings. -/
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

structure Load (x y : Row) (j s m n : Nat) (q : Point) (w r : Nat → Bool) (c : Bool) : Prop where
  patch : Patch x y q.slot (2*n+3)
  answers : Index.Works y j q (Index.closed w r (2*n)) (2*n+1)
  stored : right y (tick s (m+1)) (Index.stop q n)=c

variable {x y z : Row} {j s m n k : Nat} {q : Point} {w r : Nat → Bool} {b : Bool}

theorem load (x : Row) (j s m n : Nat) (q : Point) (w r : Nat → Bool) (c : Bool) :
    ∃y,Load x y j s m n q w r c := by
  let v := Index.closed w r (2*n)
  let a := Index.pack x j q v (2*n+1)
  obtain ⟨p,u⟩ := Index.compiled x j q v (2*n+1)
  obtain ⟨y,h,e⟩ := Flow.setOne a (Index.stop q n) (tick s (m+1)) c
  refine ⟨y,?_,Index.keep u ?_,e⟩
  · intro i l
    rw [h i (by unfold Index.stop place Flow.site;unfold Flow.site at l;omega)]
    exact p _ (by unfold Flow.site at *;omega)
  exact fun i l => h i (by unfold Index.stop place Flow.site;unfold place Flow.site at l;omega)

theorem differences (u : Load x y j s m n q w (Bridge.output z j q) b)
    (e : Index.Winner w (Bridge.output z j q) (2*n) k) :
    Bridge.Diff y z j q k :=
  Index.difference (c:=right y (q.tick*4) (Index.stop q n)) ⟨u.answers,rfl⟩ e

theorem values (u : Load x y j s m n q w r b) (l : k<2*n) :
    Bridge.output y j q k=w k := by
  rw [u.answers _ (by omega),Index.closed,if_pos l]

theorem correct (a : Pick x s m q)
    (f : Link y (tick s (m+1)) (destination q k).slot (destination q k).side)
    (e : Index.Winner w r (2*n) k) :
    Index.Full y (phase q) n ↔ Index.Match w r (2*n) := by
  rw [←appointment a] at f
  exact Index.full f e

end Rule30.WriteChain.Select.Bank.Vote.East.Cadence
