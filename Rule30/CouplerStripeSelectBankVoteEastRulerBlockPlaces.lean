import Rule30.CouplerStripeSelectBankVoteEastRulerBlockPhase

/-! At least every second power of two among the
phases contributes a strictly deeper payload. The same words
thus pass through many different starting addresses. -/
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

def power (i : Nat) := 2^(2*i)

variable {x : Row} {j s e i k : Nat} {p r v : Point} {q : Nat → Point}

theorem position (d : Phase x s e (power i) r) :
    Visit x (pulse s (2*i)) r.slot r.side := by
  have f : Visit x r.tick r.slot r.side := d.ready
  rw [d.date] at f
  exact f

theorem advancing (h : Seed x j) (c : Clock x s)
    (u : Phase x s e (power i) r) (w : Phase x s e (power k) v) (l : i<k) :
    r.slot<v.slot := by
  have a := position u
  obtain ⟨y,b,g⟩ := visit h (atTime c (2*i+1))
  obtain ⟨z,d,f⟩ := visit h (atTime c (2*i+2))
  have t := monotone h c (show 2*i+2≤2*k by omega) f (position w)
  rw [twice] at g
  rw [twice,twice] at f
  exact Nat.lt_of_lt_of_le (advances h a g f) t

theorem places (h : Seed x j) (a : Base x s e p q) (l : 2*i≤e) :
    ∃r,Phase x s e (power i) r ∧
      ∀k : Nat,k<i → ∀v,Phase x s e (power k) v → v.slot<r.slot := by
  have y : power i<count e := by
    have f : 2^(2*i)≤2^e := Nat.pow_le_pow_right (by decide) l
    have g : 0<2^e := Nat.pow_pos (by decide)
    rw [power,count,Nat.pow_succ]
    omega
  obtain ⟨r,z⟩ := a.phase h (Nat.pow_pos (by decide)) y
  exact ⟨r,z,fun _ g _ v => advancing h a.clock v z g⟩

end Rule30.WriteChain.Select.Bank.Vote.East.Ruler.Block
