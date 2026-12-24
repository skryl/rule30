import Rule30.CouplerStripeSelectBankVoteEastRulerBlockResult

/-! The occurrences of one selected marker are
periodic. Halfway between consecutive occurrences lies the
first later selection of a strictly deeper marker. -/
namespace Rule30.WriteChain.Select.Bank.Vote.East.Ruler.Suffix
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
open Block (Base Setup Phase Operation period atBlock Tracks)

def turn (k t : Nat) := 2^k-1+2^(k+1)*t
def later (k t : Nat) := turn k t+2^k
def lift (k i : Nat) := k+1+i

theorem assigned (k t : Nat) : turn k t+1=2^k*(2*t+1) := by
  have y : 0<2^k := Nat.pow_pos (by decide)
  rw [turn,Nat.mul_succ,←Nat.mul_assoc,Nat.pow_succ]
  omega

theorem following (k t : Nat) : later k t+1=2^(k+1)*(t+1) := by
  have y : 0<2^k := Nat.pow_pos (by decide)
  rw [later,turn,Nat.mul_succ,Nat.pow_succ,Nat.mul_two]
  omega

theorem offset (k t i : Nat) :
    turn k (t+2^i)=turn k t+2^(lift k i) := by
  rw [turn,turn,Nat.mul_add,←Nat.add_assoc,lift,Nat.pow_add 2 (k+1) i]

theorem deeper {t i u : Nat} (k : Nat) (e : t+1=2^i*(2*u+1)) :
    later k t+1=2^(lift k i)*(2*u+1) := by
  rw [following,e,lift,Nat.pow_add 2 (k+1) i,Nat.mul_assoc]

theorem first {k t m b v : Nat} (a : turn k t<m) (d : m<later k t)
    (e : m+1=2^b*(2*v+1)) : b<k := by
  by_cases z : k≤b
  · let u := 2^(b-k)*(2*v+1)
    have w : m+1=2^k*u := by
      unfold u
      rw [←Nat.mul_assoc,←Nat.pow_add,Nat.add_sub_of_le z,e]
    have f := assigned k t
    unfold later at d
    by_cases g : u≤2*t+1
    · have := Nat.mul_le_mul_left (2^k) g
      omega
    have r := Nat.mul_le_mul_left (2^k) (show 2*t+1+1≤u by omega)
    rw [Nat.mul_succ] at r
    omega
  omega

variable {x : Row} {j k t b m : Nat} {p z : Point} {q : Nat → Point}

theorem atTurn (a : Levels x p q) (h : Seed x j) (k t : Nat) :
    Reads x j p q (turn k t) k (send (q k) t) := read a h (assigned k t)

theorem between (a : Levels x p q) (h : Seed x j) (u : Reads x j p q m b z)
    (f : turn k t<m) (r : m<later k t) : b<k := by
  obtain ⟨d,v,e⟩ := factor (m+1) (by omega)
  rw [Block.unique u.word ((a.digits h).1.changes.compare e)]
  exact first f r e

end Rule30.WriteChain.Select.Bank.Vote.East.Ruler.Suffix
