import Rule30.MovingReelMarchTripleRelease

/-!
The NOR of two inputs and an independent third input undergo
a complete Duo storage round trip. The two delays may vary
independently. A single pair of periodic exteriors suffices.
-/
namespace Rule30.MovingReel.March.Triple
open Rotor.Front.Pair.Compass.Queue.Flare (bit Base)
open ForwardLoom.Braid (view view_run)
open Echo (Has)
open Fifo (lane)

def gate (d : Nat) : Duo.Instruction := ⟨Bool.xor,d⟩
def supply (d : Nat) (p : Row) := Duo.install (gate d) p
def ticks (m d : Nat) := duration m+Duo.time (gate d)
def offset (m d : Nat) := distance m+Duo.distance (gate d)
def done (z : Row) (m d : Nat) := view (run z (ticks m d)) (-(offset m d:Int))
def phase (m d : Nat) : Int := 252+39*↑(ticks m d)-offset m d
def ending (m d : Nat) : Row := fun j=>bit (phase m d+j)
def finite (m d : Nat) (a b c : Bool) := boot m (supply d (ending m d)) a b c

variable (m d : Nat) (p : Row) (a b c : Bool)

theorem erase : (gate d).op (toggle a b c) a=(!(b || c)) := by
  cases a <;> cases b <;> cases c <;> rfl

theorem ports : lane (exit (boot m (supply d p) a b c) m) 1=toggle a b c ∧
    lane (exit (boot m (supply d p) a b c) m) 2=a :=
  let h := direct m (supply d p) a b c
  let v := Duo.staged (u:=gate d) (p:=p) h.1 h.2
  ⟨v.1,v.2.1⟩

theorem hidden {i : Nat} (l : i≤d) :
    Has (station (exit (boot m (supply d p) a b c) m) (12+2*i)) (Duo.stored a (!(b || c))) := by
  have h := direct m (supply d p) a b c
  rw [←erase d a b c]
  exact Duo.waiting (u:=gate d) (p:=p) h.1 h.2 l

theorem compute :
    Echo.West (done (boot m (supply d p) a b c) m d) p ∧
    Has (done (boot m (supply d p) a b c) m d) (Duo.live a (!(b || c))) := by
  have h := direct m (supply d p) a b c
  have v := Duo.round (u:=gate d) (p:=p) h.1 h.2
  have e (z : Row) : Duo.next (exit z m) (gate d)=done z m d := by
    funext j
    rw [Duo.next,exit,done,view_run,view,view,view,←run_add,ticks,offset]
    congr 1;omega
  rw [e,erase d a b c] at v
  exact v

theorem output : Has (done (finite m d a b c) m d) (Duo.live a (!(b || c))) :=
  (compute m d (ending m d) a b c).2

theorem fixedWall (j : Int) (l : j< -(offset m d:Int)-32*↑(ticks m d)) :
    finite m d a b c j=bit (252+j) := by
  have w := (compute m d (ending m d) a b c).1
  have e : Base (run (finite m d a b c) (ticks m d)) (-(offset m d:Int)) (phase m d) := by
    intro i g
    have h := w (i- -(offset m d:Int)) (by omega)
    rw [done,view,show -(offset m d:Int)+(i- -(offset m d:Int))=i by omega] at h
    exact h
  rw [Rotor.Front.Pair.Compass.Queue.Flare.Back.past e j l]
  congr 1;unfold phase;omega

theorem east (j : Int) (l : 50≤j) : finite m d a b c j=false :=
  blank _ a b c j l

end Rule30.MovingReel.March.Triple
