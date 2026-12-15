import Rule30.ForwardLoomAgeLayout

/-! Any odd sampling stride preserves the raw Queue header and
all physical tap locations. The clock is an external interpretation. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Fast.Clock
open Ruler (frame)

variable (c : Clock) (f : Nat) (h : f%2=1)

theorem changedOdd (h : f%2=1) (j : Nat) :
    Rightmost (frame c.x (c.P*f*2^j)) c.x (c.tap j) := by
  rw [Nat.mul_assoc,Nat.mul_comm f,←row]
  have e := c.stride 0 j f
  have a := c.periodic 0 j f
  rw [Nat.zero_add,c.zero,h,decide_eq_true rfl,Bool.xor_true] at e
  rw [Nat.zero_add,c.zero] at a
  exact ⟨by rw [e];simp,a⟩

def sped (h : f%2=1) (e : Nat) : Clock where
  x := c.x
  d := c.d
  P := c.P*f
  E := e
  H := c.fixed f
  B := c.distance
  L j := (c.changedOdd f h j).1

variable (e : Nat)

theorem sameTap (j : Nat) : (c.sped f h e).tap j=c.tap j :=
  Rightmost.unique ((c.sped f h e).change j) (c.changedOdd f h j)

theorem spaced (n : Nat) : (c.sped f h e).row n=c.row (f*n) := by
  change frame c.x (c.P*f*n)=frame c.x (c.P*(f*n))
  rw [Nat.mul_assoc]

theorem sameTable (k : Nat) : (c.sped f h e).table k c.x=c.table k c.x := by
  unfold table
  congr 1
  funext i
  have p := c.positive
  change frame c.x (c.P*f-1) (c.d+1+↑i.val)=_
  rw [show c.P*f-1=c.P*(f-1)+(c.P-1) by
    rw [Nat.mul_sub,Nat.mul_one]
    have u := Nat.le_mul_of_pos_right c.P (by omega : 0<f)
    omega,Ruler.add]
  exact Ruler.same (c.fixed (f-1)) _ _ (by omega)

theorem stillLoaded {p : CTS.Program} (g : c.Loaded p) : (c.sped f h e).Loaded p :=
  (c.sameTable f h e _).trans g

end Rule30.Rotor.Front.Pair.Compass.Queue.Fast.Clock
