import Rule30.CoarseConjugate

/-! At all positions and for every suffix length obtain both
translation invariance and the next-bit derivative. -/
namespace Rule30.Coarse
open Arithmetic (Tape Transform Signal Agree Unitriangular iterate iterate_add)
open BlockTrace (Local Blind SameAt window)
open Controlled (put put_here put_other)

variable {α : Type} {m n p t i j k : Nat} {d : Tape → α} {x y z : Tape}

variable {g : Corner}
variable (r : Stable g m p d)
include r

omit r in
theorem shiftEdge (i k : Nat) (f : Flip (phase g d (k+1)) i) :
    Edge (phase g d k) (i+1) := by
  refine ⟨transport g i,transport_onto g i,?_,fun _ _ a b => transport_edge g i a b⟩
  have e (x y : Tape) (h : phase g d k x=phase g d k y) :
      phase g d k (transport g i x)=phase g d k (transport g i y) := by
    apply f
    simpa only [phase,redo] using h
  intro x y
  refine ⟨fun h => ?_,e x y⟩
  simpa only [transport,inverse,twice,redo] using e _ _ h

theorem Stable.chain (k i : Nat) : Flip (phase g d k) i ∧ Edge (phase g d k) i := by
  induction i generalizing k with
  | zero => exact ⟨(r.independent k).start,(r.independent k).first⟩
  | succ i ih =>
    exact ⟨(ih k).2.advance (ih k).1,shiftEdge i k (ih (k+1)).1⟩

theorem Stable.flip (a : d x=d y) (i : Nat) :
    d (put x i true) = d (put y i true) := (r.chain 0 i).1 _ _ a

theorem Stable.edge (i : Nat) : Edge d i := (r.chain 0 i).2

end Rule30.Coarse
