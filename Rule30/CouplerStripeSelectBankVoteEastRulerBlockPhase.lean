import Rule30.CouplerStripeSelectBankVoteEastRulerBlockScale

/-! Every nonfinal clock in the block has a shallower
payload than the first comparison marker. The start points can
be found from fixed early visits. -/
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

structure Phase (x : Row) (s e b : Nat) (r : Point) : Prop where
  lower : 0<b
  upper : b<count e
  ready : Bridge.Ready x r
  date : r.tick=s*b

variable {x : Row} {j s e b i k l : Nat} {p r : Point} {q : Nat → Point} {u v : Bool}

theorem Base.phase (a : Base x s e p q) (h : Seed x j) (c : 0<b) (d : b<count e) :
    ∃r,Phase x s e b r := by
  obtain ⟨r,t,z⟩ := Bridge.existsPoint h (multiple a.clock b c)
  exact ⟨r,c,d,z,t⟩

theorem monotone (h : Seed x j) (c : Clock x s) (z : i≤e)
    (a : Visit x (pulse s i) k u) (d : Visit x (pulse s e) l v) : k≤l := by
  induction e generalizing l v with
  | zero =>
    rw [show i=0 by omega] at a
    exact Nat.le_of_eq (East.fixed h a d).1
  | succ e ih =>
    by_cases y : i=e+1
    · rw [y] at a
      exact Nat.le_of_eq (East.fixed h a d).1
    obtain ⟨t,g,w⟩ := visit h (atTime c e)
    have := ih (by omega) w
    rw [twice] at d
    rcases East.order h w d with z|⟨z,_,_⟩ <;> omega

theorem Phase.before (d : Phase x s e b r) (a : Base x s e p q) (h : Seed x j) :
    r.slot≤p.slot := by
  obtain ⟨i,u,f⟩ := factor b d.lower
  have z : i≤e := by
    by_cases y : e+1≤i
    · have g : count e≤2^i := Nat.pow_le_pow_right (by decide) y
      have l := Nat.mul_le_mul_left (2^i) (show 1≤2*u+1 by omega)
      rw [Nat.mul_one] at l
      have := d.upper
      omega
    omega
  obtain ⟨k,v,w⟩ := visit h (atTime a.clock i)
  have b' : Visit x r.tick r.slot r.side := d.ready
  rw [d.date,f,←Nat.mul_assoc] at b'
  have p' : Visit x p.tick p.slot p.side := a.start
  rw [a.date] at p'
  rw [(East.fixed h b' (East.odd h w u)).1]
  exact monotone h a.clock z w p'

theorem Phase.inside (d : Phase x s e b r) (a : Base x s e p q) :
    r.tick+s≤period p := by
  rw [d.date,←Nat.mul_succ,a.length]
  exact Nat.mul_le_mul_left s d.upper

end Rule30.WriteChain.Select.Bank.Vote.East.Ruler.Block
