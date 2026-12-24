import Rule30.CouplerStripeSelectBankVoteEastRulerProgramPair

/-! A clock spacing chosen from the two widths alone
covers the whole program and all selected dynamic controls. It
works for every program of that length and every repetition. -/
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

def bound (n : Nat) (r : Point) := 48+indexOf n r+2
def radius (n s w : Nat) := high n+48+2*pulse s w
def padding (n s w : Nat) := (radius n s w)^2
def spacing (n s w : Nat) := s*(2*padding n s w+1)

structure Ready (x : Row) (n s w : Nat) (q : Nat → Point) : Prop extends Ranks x s q where
  budget : (bound n (q w))^2<s

variable {x : Row} {n s w m k d : Nat} {q : Nat → Point}

theorem cost (x : Row) (n t i : Nat) :
    Flow.pause x (high n) (start n) t i≤47+i := by
  rw [Flow.pause,Flow.wait]
  apply Nat.le_trans (Flow.searchBound ..)
  unfold Flow.site start high
  omega

theorem lag (x : Row) (n t : Nat) (l : 48+k≤d) : date x n t k≤t+k*d := by
  induction k with
  | zero => rw [Nat.zero_mul,Nat.add_zero];exact Nat.le_refl _
  | succ k ih =>
    have y := cost x n t k
    have z := ih (by omega)
    rw [date,Flow.nextDate,Flow.endAt,Nat.succ_mul]
    unfold date at z
    omega

theorem bound_scaled (n : Nat) (r : Point) (d : Nat) :
    bound n (send r d)=bound n r := by simp only [bound,indexOf,send,Bridge.marker]

theorem sufficient (a : Ranks x s q) (v : Layout x n) (w : Nat) :
    bound n (q w)≤radius n s w := by
  have t : Visit x (q w).tick (q w).slot (q w).side := a.ready _
  have z := East.budget v.seed t
  rw [a.time] at z
  have := Bridge.atMarker (q w)
  unfold radius bound indexOf start high
  omega

theorem ready (a : Ranks x s q) (v : Layout x n) (w : Nat) :
    Ready x n (spacing n s w) w (fun i => send (q i) (padding n s w)) := by
  have c : (bound n (q w))^2≤padding n s w :=
    Nat.pow_le_pow_left (sufficient a v w) 2
  refine ⟨a.scaled v.seed _,?_⟩
  rw [bound_scaled,spacing]
  exact Nat.lt_of_lt_of_le (show (bound n (q w))^2<2*padding n s w+1 by omega)
    (Nat.le_mul_of_pos_left _ a.clock.1)

end Rule30.WriteChain.Select.Bank.Vote.East.Ruler.Program
