import Rule30.CouplerStripeSelectBankVoteEastRulerOrder

/-! One odd multiplier works uniformly on every
round. Each of the selected answers and the following timing
choices arrives before the next even clock. -/
namespace Rule30.WriteChain.Select.Bank.Vote.East.Ruler
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 160000

open Carrier (ray Agree)
attribute [local irreducible] Carrier.ray
open Switch.Register (right Shared Cycle)
attribute [local irreducible] Switch.Register.right
open Bridge (Point place)
attribute [local irreducible] Strip.cutoff Strip.lag Strip.required
open Bridge (Before)

def reach (j : Nat) (p r : Point) := j+2*p.slot+index p r+5

def cost (j : Nat) (p r : Point) := p.slot+5+(reach j p r)^2

structure Window (x : Row) (j n : Nat) (p : Point) (q : Nat → Point)
    : Prop extends Levels x p q where
  room : cost j p (q n)≤p.tick

variable {x : Row} {j n m k : Nat} {p : Point} {q : Nat → Point}

theorem scaled_cost (j : Nat) (p r : Point) (d : Nat) :
    cost j (send p d) (send r d)=cost j p r := by
  simp only [cost,reach,index,Bridge.marker,send]

theorem covers (t d : Nat) (l : 0<t) : d≤t*(2*d+1) := by
  have u := Nat.mul_le_mul_right (2*d+1) (show 1≤t from l)
  rw [Nat.one_mul] at u
  omega

theorem widen (a : Levels x p q) (h : Seed x j) (n : Nat) :
    ∃d : Nat,Window x j n (send p d) (fun i => send (q i) d) := by
  let d := cost j p (q n)
  have v : Visit x p.tick p.slot p.side := a.start
  refine ⟨d,a.scaled h d,?_⟩
  rw [scaled_cost]
  exact covers p.tick d v.tick.1

private theorem estimate {t s d u r k n : Nat}
    (a : k≤d) (b : n≤s+k*d) (c : s≤t+u+4)
    (e : u+5+d^2≤r) : n<t+r := by
  have f := Nat.mul_le_mul_right d a
  rw [Nat.pow_two] at e
  omega

theorem Window.ready (a : Window x j n p q) (m : Nat)
    (l : k≤index p (q n)+5) : Bridge.date x j (send p m) k<arrival p m := by
  let d := reach j p (q n)
  have u : j+2*(send p m).slot+k≤d := by
    change j+2*p.slot+k≤j+2*p.slot+index p (q n)+5
    omega
  have z := Cadence.lag x j (send p m) u
  have b : k≤d := Nat.le_trans (Nat.le_add_left ..) u
  have c := a.room
  unfold cost at c
  rw [arrival_time]
  exact estimate b z (Strip.sourceTime (send p m)).2 c

end Rule30.WriteChain.Select.Bank.Vote.East.Ruler
