import Rule30.DoubleRelayBobbinTrackSevenWheelFerryPlan

/-! Install a fixed table and a fixed lane to the west of the selected command ray. The tap and every earlier tap retain their full histories. -/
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

namespace Ticket
variable (s : Ticket) (p : Program) (a : Harbor.Lane)
def west := route p a s.turn s.n s.hops
def install := Post.mount s.source s.launch (s.hops+84) (s.west p a)
def edited := Quiet.Beam.veto (s.install p a) s.launch s.site

theorem upper (t : Nat) (j : Int) (l : s.tap+↑t≤j) :
    run (s.install p a) t j=run s.source t j := by
  apply Post.keep
  rwa [s.cut]

theorem literal (j : Int) (l : 0≤j) : s.install p a j=s.source j := by
  exact s.upper p a 0 j (by rw [tap,East.tap];omega)

theorem preserves (j t : Nat) (l : j≤s.i) :
    run (s.install p a) t ((East.gate s.P s.v).tap (3*j+1)+↑t)=
    run s.source t ((East.gate s.P s.v).tap (3*j+1)+↑t) := by
  apply s.upper
  unfold tap
  rcases Nat.lt_or_eq_of_le l with b|b
  · have := (East.gate s.P s.v).decreasing (show 3*j+1<3*s.i+1 by omega)
    omega
  rw [b]
  exact Int.le_refl _

theorem copies (j k : Nat) (l : j≤s.i) :
    run (s.install p a) (East.date s.P s.v j k) (East.site s.P s.v j k)=
    Duo.samples s.P s.v true j :=
  (s.preserves p a j _ l).trans (East.copy ..)

variable {H : Prop} (h : Emitter s.P s.v H)
include h

theorem sampled : run (s.install p a) s.launch s.site=s.bit :=
  (Post.raw ..).trans (s.genuine h)

theorem shipped : Receipt (run (s.install p a) s.launch) p a s.turn s.n s.hops s.bit := by
  apply receive
  rw [←s.genuine h]
  exact Post.launched ..

theorem veto : Receipt (s.edited p a) p a s.turn s.n s.hops (!s.bit) := by
  apply receive
  rw [←s.genuine h]
  exact Post.toggle ..

theorem column :
    Diagonal.data (s.install p a) s.turn=s.bit ∧
    Diagonal.enable (s.install p a) s.turn=true := by
  have f := s.shipped p a h
  have c := s.clock.1
  rw [Diagonal.data,Diagonal.enable,
    show 1048576*s.turn+13577=s.launch+(flight s.n s.hops+662) by omega,
    show 1048576*s.turn+13578=s.launch+(flight s.n s.hops+663) by omega]
  constructor
  · rw [run_add];exact f.data
  rw [run_add]
  exact f.enable

theorem enter :
    Ready (run (s.install p a) (1048576*(s.turn+1))) (control p (s.turn+1))
      (Diagonal.encode (p.next (phase s.turn) (Harbor.state a) s.bit)) := by
  have f := (s.shipped p a h).ready
  have c := s.clock.1
  rwa [←run_add,show s.launch+(flight s.n s.hops+1035661)=1048576*(s.turn+1) by omega] at f

end Ticket

end Rule30.TrackChime.Seven.Wheel.Ferry
