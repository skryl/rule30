import Rule30.DoubleRelayBobbinTrackSevenWheelFerryHop

/-! The appointment depends on the command geometry alone. All three live states and both payloads use the same clock. -/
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

structure Ticket where
  P : Word
  v : Word
  i : Nat
  k : Nat
  tuned : Duo.Tuned P
  rank : 0<i
  retry : 0<k

namespace Ticket
variable (s : Ticket)
def source := East.row s.P s.v
def raw := East.date s.P s.v s.i s.k
def pos := East.site s.P s.v s.i s.k
def bit := Duo.samples s.P s.v true s.i
def d := (s.pos-246).toNat
def e := waitTicks s.i s.d
def n := spins s.i s.d
def hops := s.d+s.e-2
def launch := s.raw+s.e
def turn := (s.raw+extra s.d s.e s.n-13570)/1048576
def site := Post.here (s.hops+84)
def tap := (East.gate s.P s.v).tap (3*s.i+1)

theorem room : 248≤s.pos := by
  have g := (East.ahead s.P s.v s.i s.k).resolve_right (Nat.ne_of_gt s.retry)
  have u : 16≤East.stepSize s.P s.v s.i := by
    rw [East.power s.v s.tuned]
    exact Nat.pow_le_pow_right (by decide : 0<2) (show 4≤East.exponent s.P s.v s.i by
      unfold East.exponent;omega)
  have v := Nat.mul_le_mul (show 24≤28*s.k-4 by have := s.retry;omega) u
  unfold pos
  omega

theorem fixed : s.site=s.pos+↑s.e := by
  have := s.room
  unfold site Post.here hops d
  omega

theorem cut : Post.start s.launch (s.hops+84)=s.tap := by
  change s.site-↑s.launch=s.tap
  rw [s.fixed,launch,raw,pos,East.site,tap]
  omega

theorem clock :
    s.launch+(flight s.n s.hops+655)=1048576*s.turn+13570 ∧
    1048576*s.turn%7=East.tick s.P s.v s.i%7 := by
  have a := East.lattice s.tuned s.v s.i s.k
  have g := aligned s.i s.d
  change s.raw%1048576=1 at a
  change extra s.d s.e s.n%7340032=2110721 at g
  have h := East.mod7 s.P s.v s.i s.k
  change s.raw%7=_ at h
  have z : 2≤s.d := by have := s.room;unfold d;omega
  unfold turn launch flight hops extra
  unfold extra at g
  omega

theorem phase_eq : (phase s.turn).val=East.tick s.P s.v s.i%7 := s.clock.2

theorem speed (g : 4893353≤s.i) : s.n=0 := late s.d g

theorem genuine {H : Prop} (h : Emitter s.P s.v H) :
    run s.source s.launch s.site=s.bit := by
  rw [s.fixed]
  exact ((East.corridor h s.i s.k).drift s.e (available s.d s.rank)).1

end Ticket

end Rule30.TrackChime.Seven.Wheel.Ferry
