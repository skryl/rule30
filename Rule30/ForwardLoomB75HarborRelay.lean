import Rule30.ForwardLoomB75HarborGate

namespace Rule30.ForwardLoom.B75.Harbor
open Rule30.TagRelay Rule30.TagRelay.Apex
open Rule30.HiddenTile
open Rule30.HiddenTile.Holly.Home.Sixteen (Nibble Ready span code)
open Rule30.Ruler (frame)
open Rule30.HiddenTile.Fir (view)
open Rule30.Routing.Op (LeftEq)
open Rule30.Packet (Has agree evolve)
open Rule30.Plan.Packed (join)
open Rule30.TrackChime hiding span
open Rule30.TrackChime.Trio (State)
open Rule30.HiddenTile.Ivy.Bud (Stored)
set_option Elab.async false
set_option maxHeartbeats 2000000

/-! A positive number of Courier hops drives any one of the live
phases. The same side of the source works for all lower controllers. -/

def source (x : Row) (k : Nat) := view x (242+↑(k+1:Nat))
def payload (x : Row) (k : Nat) := x (246+↑(k+1:Nat))
def time (n k : Nat) := Courier.period n*(k+1)
def Sent (x y : Row) (n k : Nat) :=
  Courier.Port (source x k) (Courier.prepare n (k+1) y) (payload x k)
def launch (n k : Nat) (y : Row) (b : Bool) (east : Row) :=
  view (Courier.initial (Courier.prepare n (k+1) y) b east) (-242-↑(k+1:Nat))

variable {x y : Row} {b : Bool} {a : Lane} {n k : Nat}

theorem input (n k : Nat) (y : Row) (b : Bool) (east : Row) :
    payload (launch n k y b east) k=b := by
  rw [payload,launch,view,show -242-↑(k+1:Nat)+(246+↑(k+1:Nat):Int)=4 by omega]
  exact (Courier.window (Courier.startup _ _ _)).2.2.2.2

theorem sent (n k : Nat) (y : Row) (b : Bool) (east : Row) :
    Sent (launch n k y b east) y n k := by
  have e : source (launch n k y b east) k=Courier.initial (Courier.prepare n (k+1) y) b east := by
    funext j
    rw [source,launch,view,view]
    congr 1;omega
  rw [Sent,e,input]
  exact Courier.startup ..

theorem single (n k : Nat) (y east : Row) (j : Int) :
    launch n k y false east j≠launch n k y true east j ↔ j=246+↑(k+1:Nat) := by
  rw [launch,launch,view,view,Courier.only]
  omega

/-- From x=242−time through the entire east, the row is independent
of the receiver state, the transition table and the future program. -/
theorem common (n k : Nat) (y z : Row) (b : Bool) (east : Row)
    (j : Int) (l : 242-↑(time n k)≤j) :
    launch n k y b east j=launch n k z b east j := by
  rw [launch,launch,view,view,Courier.initial,Courier.initial]
  split
  · unfold time at l
    apply Courier.stable _ _ _ _ (by assumption) <;> rw [Nat.add_mul,Nat.one_mul] <;> omega
  rfl

/-- Keep the full returned label on the last hop. -/
theorem shipped (g : Courier.Port x (Courier.prepare n (k+1) y) b) :
    Ready (Courier.trip n x (k+1)) y (Courier.label b) := by
  have e : Courier.prepare n (k+1) y=Courier.prepare n k (Courier.load n y) :=
    Courier.Sink.concat n k 1 y
  rw [e] at g
  have h := Courier.hold (n:=n) (y:=y) (Courier.core (Courier.ship g))
  rw [Fir.view_run,←run_add] at h
  rw [Courier.next]
  exact h

theorem packet (g : Sent x y n k) :
    Ready (port (run x (time n k))) y (Courier.label (payload x k)) := by
  have h := shipped (x:=source x k) (n:=n) (k:=k) (y:=y) g
  have e : Courier.trip n (source x k) (k+1)=port (run x (time n k)) := by
    funext j
    rw [Courier.trip,source,Fir.view_run,view,view,port,time,view]
    congr 1;omega
  rwa [e] at h

theorem delivered (g : Sent x (terminal a y) n k) :
    Ready (run x (time n k+655)) y (label a (payload x k)) := by
  rw [run_add]
  exact landed (packet g)

theorem received (g : Sent x (terminal a y) n k) :
    run x (time n k+662) 17=payload x k ∧ run x (time n k+663) 17=true := by
  rw [run_add,run_add]
  exact line (packet g)

theorem phase (k : Nat) : time 391 k=73400320*(k+1) ∧
    (time 391 k+1035661)%35=1048576%35 := by
  rw [time,Courier.slow]
  omega

end Rule30.ForwardLoom.B75.Harbor
