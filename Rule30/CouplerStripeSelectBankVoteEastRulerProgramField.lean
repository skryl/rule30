import Rule30.CouplerStripeSelectBankVoteEastRulerProgramDecision
import Rule30.CouplerStripeSelectBankVoteEastRulerProgramDeadline

/-! On one stored program, every counter word appears
once per period on the same chain after that program executes.
Each selection and each control word recur arbitrarily late. -/
namespace Rule30.WriteChain.Select.Bank.Vote.East.Ruler.Program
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

structure Field (x : Row) (u : Nat → Bool) (n s w : Nat) (q : Nat → Point)
    : Prop extends Ready x n s w q where
  input : Holds x u n
  outputs : Counter (data x n s q)
  waits : Counter (times x n s q)
  change : ∀m i,Difference x n s q m i
  each : ∀m,∃k r,Selected x u n s q m k r
  again : ∀k l,∃m r,l≤m ∧ Selected x u n s q m k r
  deadline : ∀m i : Nat,i≤w →
    date x n (s*m) (n+2)<date x n (s*m) (indexOf n (q i)) ∧
    date x n (s*m) (indexOf n (q i)+2)<s*(m+1)
  physical : ∀m k r,Selected x u n s q m k r → ∀i : Nat,i≤k →
    let f := data x n s q
    let g := times x n s q
    let mark := right x r.tick (Bridge.marker (q i))
    mark=(f m i ^^ reference f i) ∧ mark=(g m i ^^ reference g i)

variable {x : Row} {u : Nat → Bool} {n s w k m : Nat} {q : Nat → Point}

theorem field (a : Ready x n s w q) (v : Holds x u n) : Field x u n s w q := by
  obtain ⟨b,c⟩ := digits a.toRanks v.toLayout
  refine ⟨a,v,b,c,difference a.toRanks v.toLayout,?_,?_,fun m _ => delivered a v.toLayout m,
    fun _ _ _ y _ => y.gate a.toRanks v.toLayout⟩
  · intro m
    obtain ⟨k,d,e⟩ := factor (m+1) (by omega)
    exact ⟨k,_,choose v a.toRanks e⟩
  intro k l
  have f := Nat.mul_le_mul_right (2*l+1) (show 1≤2^k from Nat.pow_pos (by decide))
  rw [Nat.one_mul] at f
  let m := 2^k*(2*l+1)-1
  have y : m+1=2^k*(2*l+1) := by unfold m;omega
  exact ⟨m,_,by omega,choose v a.toRanks y⟩

theorem unbounded (a : Field x u n s w q) (l d : Nat) :
    ∃m k r,l≤m ∧ d<r.slot ∧ Selected x u n s q m k r ∧
      Index.Match (data x n s q m) (reference (data x n s q)) w ∧
      Index.Match (times x n s q m) (reference (times x n s q)) w := by
  obtain ⟨m,r,g,v⟩ := a.again (w+2*d) l
  have := a.toRanks.deep a.input.seed (w+2*d)
  have := Bridge.atMarker (q (w+2*d))
  exact ⟨m,w+2*d,r,g,by rw [v.slot];omega,v,v.word.test.mpr (by omega),
    v.timing.test.mpr (by omega)⟩

end Rule30.WriteChain.Select.Bank.Vote.East.Ruler.Program
