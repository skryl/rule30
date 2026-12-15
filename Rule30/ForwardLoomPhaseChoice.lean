import Rule30.ForwardLoomHistoryMinimum

/-! A common initial reference phase separates two distinct
strobe counts on one and the same raw Queue tap. Neither the
strobe period nor the spacing of the two counts is changed. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Fast.Clock

private def crossing (f : Nat → Bool) : Nat → Nat
  | 0 => 0
  | k+1 => if f k=f (k+1) then crossing f k else k

private theorem changes (f : Nat → Bool) (k : Nat) (h : f 0≠f k) :
    crossing f k<k ∧ f (crossing f k)≠f (crossing f k+1) := by
  induction k with
  | zero => exact False.elim (h rfl)
  | succ k ih =>
    rw [crossing]
    split
    · rename_i e
      obtain ⟨a,d⟩ := ih (by rwa [e])
      exact ⟨by omega,d⟩
    exact ⟨Nat.lt_succ_self _,by assumption⟩

variable (c : Clock)

def probe (k r d i : Nat) := c.row (r+d*i) (c.tap k)
def jump (k r d n : Nat) := crossing (c.probe k r d) n

def align (k r d n : Nat) (b : Bool) :=
  let i := c.jump k r d n
  d*i + if c.probe k r d (i+1)=b then 0 else 2^k

theorem pair (k r d n z : Nat) (b : Bool) (h : d*n=2^k*z) (o : z%2=1) :
    let a := c.align k r d n b
    c.row (a+r) (c.tap k)=(!b) ∧ c.row (a+d+r) (c.tap k)=b := by
  have g : c.probe k r d 0≠c.probe k r d n := by
    rw [probe,probe,Nat.mul_zero,Nat.add_zero,h,c.stride,o,decide_eq_true rfl,Bool.xor_true]
    simp
  let i := c.jump k r d n
  have e : c.probe k r d i≠c.probe k r d (i+1) := (changes _ _ g).2
  have f : c.probe k r d i=(!c.probe k r d (i+1)) := Bool.eq_not_of_ne e
  have a : c.row (d*i+r) (c.tap k)=(!c.probe k r d (i+1)) := by
    rw [Nat.add_comm]
    exact f
  have l : c.row (d*i+d+r) (c.tap k)=c.probe k r d (i+1) := by
    rw [probe,Nat.mul_succ,Nat.add_comm r]
  dsimp only [align]
  change c.row (d*i+(if c.probe k r d (i+1)=b then 0 else 2^k)+r) (c.tap k)=(!b) ∧
    c.row (d*i+(if c.probe k r d (i+1)=b then 0 else 2^k)+d+r) (c.tap k)=b
  split
  · rename_i v
    rw [Nat.add_zero,a,l,v]
    exact ⟨rfl,rfl⟩
  rename_i v
  rw [show d*i+2^k+r=d*i+r+2^k by omega,
    show d*i+2^k+d+r=d*i+d+r+2^k by omega,
    Bool.eq_not_of_ne (c.front _ _).1,Bool.eq_not_of_ne (c.front _ _).1,
    a,l,Bool.eq_not_of_ne v]
  simp

end Rule30.Rotor.Front.Pair.Compass.Queue.Fast.Clock
