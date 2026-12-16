import Rule30.DoubleRelayBobbinTrackSevenWheelJet

/-! A fast absolute appointment for any sufficiently distant bit on the literal lattice. The same route works for both payloads and any of the three live lanes. -/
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

def distance (x : Int) := (x-908358).toNat
def due (t : Nat) (x : Int) := t+2097151+Q*hops (distance x)

theorem order {t u : Nat} {x y : Int} (a : t<u) (l : x≤y) :
    due t x<due u y := by
  have := Sprint.monotone (d:=distance x) (e:=distance y) (by unfold distance;omega)
  unfold due Q
  omega

theorem residue (t : Nat) (x : Int) : due t x%7=t%7 := by unfold due Q;omega

theorem absolute {t : Nat} (x : Int) (l : t%1048576=1) :
    1048576*(due t x/1048576)=due t x := by unfold due Q;omega

structure Plan where
  time : Nat
  pos : Int
  whole : time%1048576=1
  room : 2^60≤pos

namespace Plan
variable (s : Plan)
def d := distance s.pos
def k := s.d+908194
def m := due s.time s.pos/1048576
def tap := s.pos-↑s.time
def west (p : Program) (a : Harbor.Lane) := route p a s.m s.d
def install (x : Row) (p : Program) (a : Harbor.Lane) :=
  Post.mount x s.time s.k (s.west p a)
def bit (x : Row) := run x s.time s.pos

theorem range : D*D≤s.d := by
  have := s.room
  unfold d distance D
  omega

theorem placed : Post.here s.k=s.pos := by
  have := s.room
  unfold Post.here k d distance
  omega

theorem start : Post.start s.time s.k=s.tap := by rw [Post.start,s.placed,tap]

theorem clock : 1048576*s.m=due s.time s.pos := absolute _ s.whole

theorem phase_eq : (phase s.m).val=s.time%7 :=
  (congrArg (·%7) s.clock).trans (residue ..)

theorem elapsed : s.time+(flight s.d+655)=1048576*s.m+13570 := by
  rw [s.clock,flight,d,due]
  omega

variable (x : Row) (p : Program) (a : Harbor.Lane)
theorem keep (t : Nat) (j : Int) (l : s.tap+↑t≤j) :
    run (s.install x p a) t j=run x t j := by
  apply Post.keep
  rwa [s.start]

theorem contact : run (s.install x p a) s.time s.pos=s.bit x :=
  s.keep x p a _ _ (by unfold tap;omega)

theorem delivered : Receipt (run (s.install x p a) s.time) p a s.m s.d (s.bit x) := by
  apply receive s.range
  rw [bit,←s.placed]
  exact Post.launched ..

theorem veto :
    Receipt (Quiet.Beam.veto (s.install x p a) s.time s.pos) p a s.m s.d (!s.bit x) := by
  apply receive s.range
  rw [bit,←s.placed]
  exact Post.toggle ..

end Plan

end Rule30.TrackChime.Seven.Wheel.Jet
