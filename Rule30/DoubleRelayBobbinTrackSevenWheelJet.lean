import Rule30.DoubleRelayBobbinTrackSevenWheelFerryResult
import Rule30.TrackChimeSprintFlight

/-! The last sprint pays the entire seven-phase timing correction. No command delay, drift or padding, including the original sample at rank zero. -/
namespace Rule30.TrackChime.Seven.Wheel.Jet
open TagRelay TagRelay.Apex
open HiddenTile
open HiddenTile.Holly.Home.Sixteen (Ready)
open HiddenTile.Fir (view)
open DoubleRelay.Bobbin.Track
open DoubleRelay.Bobbin.Track.Latch
open DoubleRelay.Bobbin.Track.Latch.Duo
open ForwardLoom.B75
open Sprint (D Q hops)
open HiddenTile.Ivy.Fifo (Word)
set_option Elab.async false
set_option maxHeartbeats 2200000

def last : Sprint.Hop :=
  ⟨161,129546,[12],by decide,by decide,by decide +kernel⟩

theorem cost : Sprint.ticks last=2096334 ∧ Sprint.width last=908112 := by decide +kernel

def flight (d : Nat) := Q*hops d+2110066
def path (d : Nat) (y : Row) := Sprint.west d 0 (Sprint.load last y)

variable {x y : Row} {d : Nat} {b : Bool}

theorem dock (l : D*D≤d)
    (g : Courier.Port (Post.source x (d+908194)) (path d y) b) :
    Ready (Harbor.port (run x (flight d))) y (Courier.label b) := by
  unfold Post.source path at g
  have f := Sprint.flight (b:=b) (j:=0) (d:=d) (x:=x) (t:=0) (r:=160+Int.ofNat (d+908194))
    (y:=Sprint.load last y) l (show 0<2 by decide) g
  have w := Sprint.returnLabel last f
  have eq : Sprint.move last
      (Fir.view (run x (0+Sprint.elapsed d 0)) (160+Int.ofNat (d+908194)-↑d)) =
      Harbor.port (run x (flight d)) := by
    funext j
    rw [Sprint.move,Fir.view_run,←run_add,Harbor.port,Fir.view,Fir.view,Fir.view,
      cost.1,cost.2,Sprint.elapsed,flight]
    rw [show 0+(Q*hops d+1048576*0+13732)+2096334=Q*hops d+2110066 by omega]
    apply congrArg
    change (160:Int)+↑(d+908194:Nat)-↑d+(-↑(908112:Nat)+j)=242+j
    omega
  rwa [eq] at w

theorem rate (l : D*D≤d) :
    436*(flight d+655)≤1000*(d+908112) ∧ 1000*(d+908112)≤437*(flight d+655) := by
  unfold D at l
  unfold flight Sprint.hops D Q
  omega

def route (p : Program) (a : Harbor.Lane) (m d : Nat) :=
  path d (Harbor.terminal a (Harbor.program (policy p (phase m)) 0 (control p (m+1))))

structure Receipt (x : Row) (p : Program) (a : Harbor.Lane) (m d : Nat) (b : Bool) : Prop where
  data : run x (flight d+662) 17=b
  enable : run x (flight d+663) 17=true
  ready : Ready (run x (flight d+1035661)) (control p (m+1))
    (Diagonal.encode (p.next (phase m) (Harbor.state a) b))

theorem receive {p : Program} {a : Harbor.Lane} {m : Nat} (l : D*D≤d)
    (g : Courier.Port (Post.source x (d+908194)) (route p a m d) b) :
    Receipt x p a m d b := by
  have w := dock (y:=Harbor.terminal a (Harbor.program (policy p (phase m)) 0
    (control p (m+1)))) l g
  obtain ⟨v,u⟩ := Harbor.line w
  constructor
  · rw [run_add];exact v
  · rw [run_add];exact u
  · rw [run_add]
    exact Harbor.update (p:=policy p (phase m)) (d:=0) w

end Rule30.TrackChime.Seven.Wheel.Jet
