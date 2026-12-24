import Rule30.CouplerStripeSelectBankVoteEastRulerResult

/-! Choose a late doubling whose successor advances.
A common odd stretch leaves all its marker positions unchanged
and provides enough time between every pair of clocks. -/
namespace Rule30.WriteChain.Select.Bank.Vote.East.Ruler.Block
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 140000

open Carrier (ray Agree)
attribute [local irreducible] Carrier.ray
open Switch.Register (right Shared Cycle)
attribute [local irreducible] Switch.Register.right
open Bridge (Point place)
attribute [local irreducible] Strip.cutoff Strip.lag Strip.required
open Bridge (Before)

def count (e : Nat) := 2^(e+1)
def period (p : Point) := p.tick+p.tick
def allowance (j : Nat) (r : Point) := r.slot+5+(j+(-Bridge.marker r).toNat+4)^2

structure Base (x : Row) (s e : Nat) (p : Point) (q : Nat → Point)
    : Prop extends Levels x p q where
  clock : Clock x s
  date : p.tick=pulse s e

structure Setup (x : Row) (j n s e : Nat) (p : Point) (q : Nat → Point)
    : Prop extends Base x s e p q where
  enough : allowance j (q n)≤s

variable {x : Row} {j n s e : Nat} {p : Point} {q : Nat → Point}

theorem base (h : Seed x j) (c : Clock x s) (l : Nat) :
    ∃e p q,l<e ∧ Base x s e p q := by
  obtain ⟨e,k,b,r,d,g,u,v,w⟩ := large h c (pulse s l)
  have y := budget h u
  have f : l<e := by
    by_cases t : e≤l
    · have z : pulse s e≤pulse s l := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) t)
      omega
    omega
  let p : Point := ⟨pulse s e,k,b⟩
  have z (i : Nat) := Bridge.existsPoint h (atTime v.tick i)
  let q := fun i => Classical.choose (z i)
  have a (i : Nat) : (q i).tick=pulse (p.tick+p.tick) i ∧ Bridge.Ready x (q i) :=
    Classical.choose_spec (z i)
  refine ⟨e,p,q,f,⟨u,fun i => (a i).2,fun i => (a i).1,?_⟩,c,rfl⟩
  have m : Visit x (q 0).tick (q 0).slot (q 0).side := (a 0).2
  rw [(a 0).1,pulse,Nat.pow_zero,Nat.mul_one] at m
  exact Nat.lt_of_lt_of_eq w (East.fixed h v m).1

theorem sameAllowance (j : Nat) (r : Point) (d : Nat) :
    allowance j (send r d)=allowance j r := by
  simp only [allowance,send,Bridge.marker]

attribute [local irreducible] allowance

theorem scale (h : Seed x j) (a : Base x s e p q) (n : Nat) :
    ∃d : Nat,Setup x j n (s*(2*d+1)) e (send p d) (fun i => send (q i) d) := by
  let d := allowance j (q n)
  refine ⟨d,⟨a.toLevels.scaled h d,multiple a.clock _ (Nat.succ_pos _),?_⟩,?_⟩
  · simp only [send,a.date,pulse,Nat.mul_right_comm s]
  rw [sameAllowance]
  exact covers s d a.clock.1

theorem Base.length (a : Base x s e p q) : period p=s*count e := by
  rw [period,a.date,←twice,count,pulse]

theorem fits (j : Nat) (p r : Point) (l : p.slot<r.slot) :
    cost j p r≤allowance j r := by
  have y : reach j p r=j+(-Bridge.marker r).toNat+4 := by
    have := Bridge.atMarker r
    unfold reach index Depth.slot
    omega
  rw [cost,allowance,y]
  exact Nat.add_le_add (Nat.add_le_add (Nat.le_of_lt l) (Nat.le_refl _)) (Nat.le_refl _)

theorem Setup.window (a : Setup x j n s e p q) (h : Seed x j) : Window x j n p q := by
  have c := fits j p (q n) (a.toLevels.below h n)
  refine ⟨a.toLevels,Nat.le_trans c (Nat.le_trans a.enough ?_)⟩
  rw [a.date,pulse]
  exact Nat.le_mul_of_pos_right _ (Nat.pow_pos (by decide))

end Rule30.WriteChain.Select.Bank.Vote.East.Ruler.Block
