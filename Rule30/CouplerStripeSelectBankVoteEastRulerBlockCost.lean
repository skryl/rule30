import Rule30.CouplerStripeSelectBankVoteEastRulerBlockRepeat

/-! A single spacing suffices for all launches
shallower than the last reserved marker. Its distance to the
eastern high bounds the common cost. -/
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

variable {x : Row} {j n s e b i k l : Nat} {p r : Point} {q : Nat → Point}

private theorem estimate {t s d u r k n : Nat}
    (a : k≤d) (b : n≤s+k*d) (c : s≤t+u+4)
    (f : u+5+d^2≤r) : n<t+r := by
  have g := Nat.mul_le_mul_right d a
  rw [Nat.pow_two] at f
  omega

theorem Setup.due (a : Setup x j n s e p q) (v : r.slot<(q n).slot)
    (u : k≤index r (q n)+5) :
    Bridge.date x j r k<r.tick+s := by
  let d := reach j r (q n)
  have y : j+2*r.slot+k≤d := by unfold d reach;omega
  have g := Cadence.lag x j r y
  have c := Nat.le_trans (fits j r (q n) v) a.enough
  unfold cost at c
  have l : k≤d := Nat.le_trans (Nat.le_add_left ..) y
  exact estimate l g (Strip.sourceTime r).2 c

theorem indexOrder (r u v : Point) (l : Bridge.marker v≤Bridge.marker u) :
    index r u≤index r v := by
  unfold index
  omega

theorem Setup.issued (a : Setup x j n s e p q) (h : Seed x j)
    (v : r.slot<(q n).slot) (l : i≤n) :
    Bridge.date x j r (index r (q i)+2)<r.tick+s := by
  have u : Bridge.marker (q n)≤Bridge.marker (q i) := by
    rcases Nat.eq_or_lt_of_le l with l|l
    · rw [l];exact Int.le_refl _
    exact Int.le_of_lt (a.toLevels.far h l)
  have := indexOrder r _ _ u
  exact a.due v (by omega)

end Rule30.WriteChain.Select.Bank.Vote.East.Ruler.Block
