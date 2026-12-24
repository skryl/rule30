import Rule30.CouplerStripeSelectBankVoteEastRulerProgramPair

/-! The first differing bit at a clock doubling reverses
both a delivered answer and a later timing choice. All earlier
answers and the programmed prefix survive this change. -/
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

structure Difference (x : Row) (n s : Nat) (q : Nat → Point) (m i : Nat) : Prop where
  before : ∀l : Nat,l<indexOf n (q i) →
    answer x n (s*(m+2^i)) l=answer x n (s*m) l ∧
    control x n (s*(m+2^i)) l=control x n (s*m) l
  date : ∀l : Nat,l≤indexOf n (q i)+1 →
    Program.date x n (s*(m+2^i)) l=(q i).tick+Program.date x n (s*m) l
  value : data x n s q (m+2^i) i=(!data x n s q m i)
  flag : times x n s q (m+2^i) i=(!times x n s q m i)

variable {x : Row} {n s : Nat} {q : Nat → Point}

theorem difference (a : Ranks x s q) (v : Layout x n) (m i : Nat) :
    Difference x n s q m i := by
  have y : Visit x (q i).tick (q i).slot (q i).side := a.ready _
  have e : Shared (Bridge.marker (q i)+1) (right x (q i).tick) x := prefixCycle v.seed y
  have f : right x (q i).tick (Bridge.marker (q i))=(!x (Bridge.marker (q i))) := by
    rw [East.blank v.seed _ (by have := a.deep v.seed i;omega)]
    exact y.gap.mark
  rw [←(near a v i).1] at e f
  have g : s*(m+2^i)=(q i).tick+s*m := by rw [a.time,pulse,Nat.mul_add,Nat.add_comm]
  constructor
  · intro l b
    rw [answer,answer,control,control,g,Ruler.output,Ruler.pause,
      Flow.equalOutput (i:=start n) e _ _ _ (by unfold Flow.site;omega),
      Flow.equalPause (i:=start n) e _ _ _ (by unfold Flow.site;omega)]
    exact ⟨rfl,rfl⟩
  · intro l b
    rw [date,date,g,Ruler.date,Flow.equalDate (i:=start n) e _ _ _ (by unfold Flow.site;omega)]
  · rw [data,data,answer,answer,g,Ruler.output]
    exact Flow.flipOutput e f _ _
  rw [times,times,control,control,g,Ruler.pause]
  have z := Flow.opposite (beacon v.seed) (room n) e f (s*m)
  exact (show ∀a b : Nat,(a=0 ↔ b≠0) → decide (a=0)=(!decide (b=0)) by
    intro a b w;by_cases e : b=0 <;> simp [e] at w ⊢ <;> simp [w]) _ _ z

theorem digits (a : Ranks x s q) (v : Layout x n) :
    Counter (data x n s q) ∧ Counter (times x n s q) :=
  ⟨counter (fun m i => (difference a v m i).value),
    counter (fun m i => (difference a v m i).flag)⟩

end Rule30.WriteChain.Select.Bank.Vote.East.Ruler.Program
