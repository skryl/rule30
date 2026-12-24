import Rule30.CouplerStripeRiseScriptPrefix

/-! Each first scan used by the program finishes early enough
for a nonoverlapping second probe, even at a two-rank jump. The
complement and first XOR are actual writes before the next launch. -/
namespace Rule30.WriteChain.Select.Bank.Vote.Rise.Offset.Stop.Delay.Pair.Script
open Switch.Register (right Shared)
open Switch.Register (Cycle)
open Depth (spot slot)
attribute [local irreducible] Switch.Register.right
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

def Small (m : Nat) (i : Int) := flight i+11≤4*weight m

def Write (x : Row) (m s : Nat) (i : Int) := ∃k a,spot k a=i ∧
  Flow.Link x (tick s) k true a ∧
  Rise.first x (tick s) k a=(!Depth.data (right x (tick s)) k) ∧
  Rise.second x (tick s) k a=
    (Rise.secondary x (Rise.start (tick s) k a) k ^^ Rise.first x (tick s) k a) ∧
  Rise.start (tick s) k a<Rise.follow x (tick s) k a ∧
  Rise.follow x (tick s) k a<tick (skip m s)

variable {x : Row} {m n s t k : Nat} {i j : Int} {a : Bool}

theorem small (r : Rank n i) (l : n≤m+2) : Small m i := by
  obtain ⟨k,b,y,rfl⟩ := r
  have g := Rise.budget y.2
  rw [Pivot.period] at g
  have f : 2^n≤2^(m+2) := Nat.pow_le_pow_right (by decide) l
  rw [Nat.pow_add] at f
  rw [Small,time,(sizes m).2.2.2,tick]
  omega

theorem short (d : Small m i) (f : i≤j) : Small m j := by
  unfold Small flight at *
  omega

theorem delay (m s : Nat) : tick (skip m s)=tick s+weight m*19 := by
  rw [skip,(sizes m).2.2.2,tick,tick,tick,Nat.mul_add,Nat.mul_assoc]

theorem quick (d : Small m i) (s : Nat) : tick s+3*flight i<tick (skip m s) := by
  rw [delay]
  unfold Small at d
  omega

theorem writes (p : Pivot.Enabled x)
    (d : Small m i) (y : Visit x (tick s) i) : Write x m s i := by
  obtain ⟨k,a,u,g,rfl⟩ := y
  rw [Small,time] at d
  have f := Rise.short g (Pivot.east (shifted p s).state) u
  have e : Rise.start (tick s) k a≤tick s+k+4 := by
    cases a <;> simp [Rise.start,Flow.begin,Depth.finish] <;> omega
  refine ⟨k,a,rfl,g,?_,?_,?_⟩
  · rw [Rise.first,Rise.start,g.reply]
    simp
  · have w := g.chain.handoff 0
    rw [Flow.operand,Flow.date,Flow.site,Int.natCast_zero,Int.sub_zero] at w
    exact w
  rw [Rise.follow,Flow.nextDate,Flow.date,Flow.endAt,delay]
  omega

end Rule30.WriteChain.Select.Bank.Vote.Rise.Offset.Stop.Delay.Pair.Script
