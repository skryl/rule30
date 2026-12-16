import Rule30.DoubleRelayBobbinTrackSevenWheelFerry
import Rule30.DoubleRelayBobbinTrackPost

/-! Pad only the first hop. Harbor consumes the last hop at the same origin for all three live states. -/
namespace Rule30.TrackChime.Seven.Wheel.Ferry
open TagRelay TagRelay.Apex
open HiddenTile
open HiddenTile.Holly.Home.Sixteen (Ready)
open HiddenTile.Fir (view)
open DoubleRelay.Bobbin.Track
open DoubleRelay.Bobbin.Track.Latch
open DoubleRelay.Bobbin.Track.Latch.Duo
open ForwardLoom.B75
open HiddenTile.Ivy.Fifo (Word)
set_option Elab.async false
set_option maxHeartbeats 1600000

def path (n k : Nat) (y : Row) := Courier.load n (Courier.prepare 0 (k+1) y)
def flight (n k : Nat) := 64360*(k+2)+187560*n

variable {x y : Row} {k n : Nat} {b : Bool}

theorem dock (g : Courier.Port (Post.source x (k+84)) (path n k y) b) :
    Ready (Harbor.port (run x (flight n k))) y (Courier.label b) := by
  have f := Courier.deliver (n:=n) (y:=Courier.prepare 0 (k+1) y) g
  have w := Harbor.shipped f
  have eq : Courier.trip 0 (Courier.move n (Post.source x (k+84))) (k+1) =
      Harbor.port (run x (flight n k)) := by
    funext j
    rw [Courier.trip,Courier.move,Post.source,Fir.view_run,Fir.view_run,Fir.view_run,←run_add,
      Harbor.port,Fir.view,Fir.view,Fir.view,Fir.view]
    unfold Courier.period flight
    congr 1 <;> omega
  rwa [eq] at w

def route (p : Program) (a : Harbor.Lane) (m n k : Nat) :=
  path n k (Harbor.terminal a (Harbor.program (policy p (phase m)) 0 (control p (m+1))))

structure Receipt (x : Row) (p : Program) (a : Harbor.Lane) (m n k : Nat) (b : Bool) : Prop where
  data : run x (flight n k+662) 17=b
  enable : run x (flight n k+663) 17=true
  ready : Ready (run x (flight n k+1035661)) (control p (m+1))
    (Diagonal.encode (p.next (phase m) (Harbor.state a) b))

theorem receive {p : Program} {a : Harbor.Lane} {m : Nat}
    (g : Courier.Port (Post.source x (k+84)) (route p a m n k) b) :
    Receipt x p a m n k b := by
  have w := dock (y:=Harbor.terminal a (Harbor.program (policy p (phase m)) 0
    (control p (m+1)))) (n:=n) g
  obtain ⟨v,u⟩ := Harbor.line w
  constructor
  · rw [run_add];exact v
  · rw [run_add];exact u
  · rw [run_add]
    exact Harbor.update (p:=policy p (phase m)) (d:=0) w

end Rule30.TrackChime.Seven.Wheel.Ferry
