import Rule30.CouplerStripeSelectBankVoteEastIndexCompile
import Rule30.CouplerStripeSelectBankVoteEastIndexPriority

/-! After the supplied 2n answers, one final answer is
fixed opposite to the reference. It guarantees a first mismatch
even on full equality. The terminal payload is independent. -/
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

def closed (w r : Nat → Bool) (m i : Nat) :=
  if i<m then w i else !r i

def stop (p : Point) (n : Nat) := place p (2*n+2)

def Loaded (y : Row) (j : Nat) (p : Point) (w r : Nat → Bool) (n : Nat) (c : Bool) :=
  Works y j p (closed w r (2*n)) (2*n+1) ∧ right y (p.tick*4) (stop p n)=c

variable {x y z : Row} {j k n : Nat} {p : Point} {w r : Nat → Bool} {c : Bool}

theorem load (x : Row) (j : Nat) (p : Point) (w r : Nat → Bool) (n : Nat) (c : Bool) :
    ∃y,Patch x y p.slot (2*n+3) ∧ Loaded y j p w r n c := by
  let v := closed w r (2*n)
  let q := pack x j p v (2*n+1)
  obtain ⟨a,b⟩ := compiled x j p v (2*n+1)
  obtain ⟨y,h,e⟩ := Flow.setOne q (stop p n) (p.tick*4) c
  refine ⟨y,?_,keep b ?_,e⟩
  · intro i l
    rw [h i (by unfold stop place Flow.site;unfold Flow.site at l;omega)]
    exact a _ (by unfold Flow.site at *;omega)
  exact fun i l => h i (by unfold stop place Flow.site;unfold place Flow.site at l;omega)

theorem value (f : Loaded y j p w r n c) (l : k<2*n) :
    Bridge.output y j p k=w k := by
  rw [f.1 k (by omega),closed,if_pos l]

theorem difference (f : Loaded y j p w (Bridge.output z j p) n c)
    (v : Winner w (Bridge.output z j p) (2*n) k) :
    Bridge.Diff y z j p k := by
  have b := v.range
  constructor
  · intro i l
    exact (value f (by omega : i<2*n)).trans (v.before i l)
  rw [f.1 k (by omega),closed]
  by_cases d : k<2*n
  · rw [if_pos d]
    exact v.miss d
  rw [if_neg d]
  simp

end Rule30.WriteChain.Select.Bank.Vote.East.Index
