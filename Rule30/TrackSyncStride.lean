import Rule30.TrackSyncCalendar

/-! Odd dilation preserves every tap and every raw header bit.
The dilation can be applied after the receiver is attached. -/
namespace Rule30.TrackSync
open Rotor.Front.Pair.Compass
open Queue.Fast (Clock)
open Queue.Tower.Sentry.Canal
open DoubleRelay.Bobbin
open DoubleRelay.Bobbin.Track
open TrackBeacon (Word tip queue)
set_option Elab.async false
set_option maxRecDepth 5500

open Ruler (frame)
variable (c : Clock) {u : Nat} (o : u%2=1)

theorem oddFront (o : u%2=1) (j : Nat) :
    Rightmost (frame c.x (c.P*u*2^j)) c.x (c.tap j) := by
  have x : c.P*u*2^j=c.P*(2^j*u) := by rw [Nat.mul_assoc,Nat.mul_comm u]
  rw [x]
  constructor
  · change c.row (2^j*u) (c.tap j)≠c.x (c.tap j)
    have d := c.stride 0 j u
    rw [Nat.zero_add,c.zero,decide_eq_true o] at d
    rw [d];cases c.x (c.tap j) <;> decide
  intro i hi
  have f := c.periodic 0 j u i hi
  rw [Nat.zero_add,c.zero] at f
  exact f

def stride (o : u%2=1) (e : Nat) : Clock where
  x := c.x
  P := c.P*u
  d := c.d
  E := e
  B := c.distance
  H := c.fixed u
  L j := (oddFront c o j).1

theorem kept (o : u%2=1) (e j : Nat) : (stride c o e).tap j=c.tap j :=
  ((stride c o e).change j).unique (oddFront c o j)

theorem literal (o : u%2=1) (e n : Nat) :
    (stride c o e).table n (stride c o e).x=c.table n c.x := by
  unfold Clock.table
  apply congrArg List.ofFn
  funext i
  change frame c.x (c.P*u-1) (c.d+1+↑i.val)=_
  have h : c.P*u-1=c.P*(u-1)+(c.P-1) := by
    have f : c.P*(u-1+1)=c.P*u := by rw [Nat.sub_add_cancel (by omega)]
    rw [Nat.mul_succ] at f
    have := c.positive
    omega
  rw [h,Ruler.add]
  exact Ruler.same (c.fixed (u-1)) _ _ (by omega)

theorem mountedHeader (j t n r : Nat) (p : c.P=2^r) (k : Nat) :
    let x := Landing.clock c j t n r p
    x.table k x.x=c.table k c.x := by
  dsimp only
  unfold Clock.table
  apply congrArg List.ofFn
  funext i
  have l : c.tap j≤c.d := by unfold Clock.tap;omega
  change frame (Landing.board c j t n) (c.P-1) (Solo.Gate.entry t n+(c.d-c.tap j)+1+↑i.val)=_
  rw [Landing.same _ _ _ _ _ _ (by omega)]
  congr 1;omega

end Rule30.TrackSync
