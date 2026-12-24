import Rule30.CouplerStripeSelectBankVoteEastCadenceResult

/-! Choose an arbitrarily deep source whose double
advances. Every odd multiple repeats the source. The following
even multiples visit the levels of a ruler sequence. -/
namespace Rule30.WriteChain.Select.Bank.Vote.East.Ruler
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

def send (p : Point) (m : Nat) : Point := ⟨p.tick*(2*m+1),p.slot,p.side⟩
def arrival (p : Point) (m : Nat) := (p.tick+p.tick)*(m+1)

structure Levels (x : Row) (p : Point) (q : Nat → Point) : Prop where
  start : Bridge.Ready x p
  visits : ∀i,Bridge.Ready x (q i)
  times : ∀i,(q i).tick=pulse (p.tick+p.tick) i
  grows : p.slot<(q 0).slot

variable {x : Row} {j s : Nat} {p : Point} {q : Nat → Point}

theorem source (h : Seed x j) (c : Clock x s) (l : Nat) :
    ∃p q,l<p.slot ∧ Levels x p q := by
  obtain ⟨m,k,a,r,b,g,v,w,e⟩ := large h c l
  let p : Point := ⟨pulse s m,k,a⟩
  have c' : Clock x (p.tick+p.tick) := w.tick
  have f (i : Nat) := Bridge.existsPoint h (atTime c' i)
  let q := fun i => Classical.choose (f i)
  have u (i : Nat) : (q i).tick=pulse (p.tick+p.tick) i ∧ Bridge.Ready x (q i) :=
    Classical.choose_spec (f i)
  refine ⟨p,q,g,v,fun i => (u i).2,fun i => (u i).1,?_⟩
  have d : Visit x (q 0).tick (q 0).slot (q 0).side := (u 0).2
  rw [(u 0).1,pulse,Nat.pow_zero,Nat.mul_one] at d
  exact Nat.lt_of_lt_of_eq e (East.fixed h w d).1

theorem sent (h : Seed x j) (v : Bridge.Ready x p) (m : Nat) :
    Bridge.Ready x (send p m) := East.odd h v m

theorem arrival_time (p : Point) (m : Nat) :
    arrival p m=(send p m).tick+p.tick := by
  rw [arrival,send]
  simp only [Nat.mul_succ,Nat.add_mul,←Nat.mul_assoc,Nat.mul_two]
  omega

theorem shifted (p : Point) (m d : Nat) :
    (send p (m+d)).tick=(p.tick+p.tick)*d+(send p m).tick := by
  simp only [send,Nat.mul_add,Nat.add_mul,←Nat.mul_assoc,Nat.mul_two]
  omega

theorem Levels.scaled (a : Levels x p q) (h : Seed x j) (m : Nat) :
    Levels x (send p m) (fun i => send (q i) m) := by
  refine ⟨sent h a.start m,fun i => sent h (a.visits i) m,?_,a.grows⟩
  intro i
  simp only [send,a.times,pulse,←Nat.add_mul,Nat.mul_right_comm (p.tick+p.tick)]

end Rule30.WriteChain.Select.Bank.Vote.East.Ruler
