import Rule30.MotorEchoInput

/-! Run an arbitrary finite initial segment of the Compass counter.
The two traces at the lower boundary of the entire used program
are common to all starting counts. -/
namespace Rule30.Quick.Seven.Library.Steer.Motor.Landing.Counter
open Ruler (frame add same)
open Rotor.Front (shift)
open Rotor.Front.Pair


variable {x : Row} {p : Program} {k c u : Nat} {i : Int}

private theorem strip (h : Compass.Active p k c x) (lt : u<820) (hi : i≤ -939) :
    frame x u i=Compass.supply p k (-939-i).toNat u := by
  by_cases near : -940≤i
  · have e := h.side u lt (-939-i).toNat (by omega)
    rwa [show (-939:Int)-↑(-939-i).toNat=i by omega] at e
  have e := h.propagate (Nat.le_of_lt lt) (-941-i).toNat
  rwa [show (-941:Int)-↑(-941-i).toNat=i by omega,
    show (-941-i).toNat+2=(-939-i).toNat by omega] at e

theorem common (p : Program) (a b n : Nat) (lt : u<820*n) (hi : i≤ -940*↑n+1) :
    frame (source p a) u i=frame (source p b) u i := by
  let k := u/820
  let v := u%820
  have trace (m : Nat) :
      frame (source p m) u i=Compass.supply p k (-939-(i+940*↑k)).toNat v := by
    have e := strip (u:=v) (i:=i+940*↑k) (active p m k)
      (by unfold v;omega) (by unfold k;omega)
    rwa [Compass.checkpoint,Rotor.Front.move,shift,←add,
      show 820*k+v=u by unfold k v;omega,
      show i+940*↑k+ -940*↑k=i by omega] at e
  exact (trace a).trans (trace b).symm

/-- The target ray receives a result after 820 n ticks of the counter
and a final comparison taking t+1 ticks. -/
def ray (n t : Nat) := Landing.anchor (820*n+t)
def port (n t : Nat) := ray n t+↑(820*n:Nat)
def start (n d t : Nat) : Int := ray n t+↑d+940*↑n
def clock (n d t : Nat) : Row := fun i => Compass.stock 0 (i-(port n t+↑d))
def above (p : Program) (n d t c : Nat) := shift (source p c) (-(start n d t))

theorem edge (p : Program) (n d t c : Nat) (hd : 1≤d) (lt : u<820*n)
    (hi : i≤ray n t+2) :
    frame (above p n d t c) u i=frame (above p n d t 0) u i := by
  rw [above,above,Rotor.Front.move,Rotor.Front.move,shift,shift]
  exact common p c 0 n lt (by unfold start;omega)

theorem clock_phase (n d t u : Nat) (j : Int) :
    frame (clock n d t) u (port n t+↑d+j)=Compass.stock u j := by
  induction u generalizing j with
  | zero => rw [Ruler.origin,clock,show port n t+↑d+j-(port n t+↑d)=j by omega]
  | succ u ih =>
    rw [add,Rotor.tick,Compass.stock.next,ih,
      Int.add_assoc (port n t+↑d) j 1,Int.add_assoc (port n t+↑d) j 2,ih,ih]

end Rule30.Quick.Seven.Library.Steer.Motor.Landing.Counter
