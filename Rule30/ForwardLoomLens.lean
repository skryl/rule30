import Rule30.ForwardLoomGlassPhysical

/-! Multiplying a strobe period by an odd number keeps the whole
tap sequence. Choosing a multiplier congruent to one modulo sixteen
also keeps every calibrated local output at all legal launches. -/
namespace Rule30.ForwardLoom.Lens
open Rotor.Front.Pair.Compass.Queue.Fast (Clock)
open Rotor.Front.Pair.Compass.Queue (launch formula)
open Ruler (frame)

def factor (m : Nat) := 1+16*m

theorem odd (m : Nat) : factor m%2=1 := by unfold factor;omega

variable (c : Clock) (m e : Nat)

def stretch : Clock where
  x := c.x
  d := c.d
  P := c.P*factor m
  E := e
  H := c.fixed (factor m)
  B := c.distance
  L j := by
    rw [Nat.mul_assoc,Nat.mul_comm (factor m)]
    change c.row (2^j*factor m) (c.tap j)≠c.x (c.tap j)
    have u := c.stride 0 j (factor m)
    rw [Nat.zero_add,c.zero,odd] at u
    rw [u]
    simp

theorem row (n : Nat) : (stretch c m e).row n=c.row (factor m*n) := by
  change frame c.x (c.P*factor m*n)=frame c.x (c.P*(factor m*n))
  rw [Nat.mul_assoc]

theorem tap (j : Nat) : (stretch c m e).tap j=c.tap j := by
  apply Rightmost.unique ((stretch c m e).change j)
  rw [row,Nat.mul_comm]
  constructor
  · have u := c.stride 0 j (factor m)
    rw [Nat.zero_add,c.zero,odd] at u
    rw [u]
    simp [stretch]
  intro i l
  have h := c.periodic 0 j (factor m) i l
  rw [Nat.zero_add,c.zero] at h
  exact h

theorem table (k : Nat) : (stretch c m e).table k c.x=c.table k c.x := by
  have h : c.P*factor m-1=c.P*(16*m)+(c.P-1) := by
    rw [factor,Nat.mul_add,Nat.mul_one]
    have := c.positive
    omega
  unfold Clock.table
  congr 1
  funext i
  change frame c.x (c.P*factor m-1) (c.d+1+↑i.val)=_
  rw [h,Ruler.add]
  exact Ruler.same (c.fixed _) _ _ (by omega)

theorem slot (i : Nat) : Glass.slot (stretch c m e) i=Glass.slot c i := tap ..

theorem extra (m i : Nat) (w : List Bool) :
    factor m*launch (3*i) w=launch (3*i) w+2^(3*i+4)*(m*
      (Rotor.Front.Pair.Compass.Queue.body w+1)) := by
  rw [factor,Nat.add_mul,Nat.one_mul,formula,Nat.pow_add,Nat.mul_left_comm (16*m),
    Nat.mul_assoc (2^(3*i)),Nat.mul_assoc 16]

theorem ready {f : Glass.Rule} {i : Nat} (a : Glass.Ready f c i) :
    Glass.Ready f (stretch c m e) i := by
  intro b
  rw [slot,row,extra,←a b]
  apply Glass.alike
  intro r l _
  exact c.periodic _ _ _ _ (by have := Glass.span c i;omega)

end Rule30.ForwardLoom.Lens
