import Rule30.DoubleRelayBobbinTrackSevenWheelReturn
import Rule30.DoubleRelayBobbinTrackPostReaderHeader
import Rule30.DoubleRelayBobbinTrackSevenPendulumRead
import Rule30.DoubleRelayBobbinTrackSevenPendulumActive

/-! An active two-high station supplies all the moving tap witnesses for the literal Duo input on its own orbit. The source-to-station wire is still a separate condition. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Post.Reader
open Rotor.Front.Pair.Compass.Queue hiding pause
open Rotor.Front.Pair.Compass.Queue.Fast (Clock)
open HiddenTile.Ivy.Fifo (Word)
open HiddenTile.Ivy hiding gap
open ForwardLoom.Spur
open Walker (Hands)
set_option Elab.async false
set_option maxHeartbeats 1600000

namespace Duo
open TrackChime
open TrackChime.Seven
open Latch.Duo
variable (P v : Word)

def row := Pendulum.install 4 0 (East.row P v)
theorem armed : Pendulum.Armed 4 0 (row P v) := Pendulum.ready ..

theorem literal (j : Int) (l : 28≤j) :
    row P v j=east (Latch.Duo.program P) (tape v) 28 j := by
  have a := Pendulum.free 4 0 (East.row P v) (j-28) (by omega)
  rw [show 28+(j-28)=j by omega] at a
  exact a

theorem returns : ∀i≥(28:Int),
    Ruler.frame (row P v) (period (Latch.Duo.program P) (tape v)) i=row P v i := by
  intro i l
  rw [Ruler.same (literal P v) _ _ l,literal P v i l]
  exact periodic _ _ 28 _ l

def clock : Clock := TrackChime.Cycle.clock (row P v) 7340032 (period (Latch.Duo.program P) (tape v))
  0 28 (Pendulum.active (armed P v)) (Nat.le_trans (by decide) (scale _ _)) (returns P v)

def time (i : Nat) := tick (clock P v) (Latch.Duo.program P) (tape v) i
def site (i : Nat) := pin (clock P v) (Latch.Duo.program P) (tape v) i
def arrive (i : Nat) := time P v i+2097152
def stream (t : Nat) := ∃i,run (row P v) (time P v i) (site P v i)=true ∧ arrive P v i=t

theorem grid : Pendulum.Gridded (stream P v) := by
  rintro _ ⟨i,_,rfl⟩
  rw [arrive,time,tick,due,show (clock P v).P=period (Latch.Duo.program P) (tape v) from rfl,bigger]
  rw [Nat.mul_right_comm]
  omega

variable {P v} {H : Prop} (h : Latch.Emitter P v H)
include h

theorem read (i : Nat) : run (row P v) (time P v i) (site P v i)=samples P v true i :=
  (Reader.read (clock P v) (Latch.Duo.live h) i).trans (Latch.Duo.actual h true i).symm

theorem ordered {i j : Nat} (g : i<j) :
    arrive P v i<arrive P v j ∧ site P v i<site P v j := by
  have a := Reader.ordered (clock P v) (Latch.Duo.live h) g
  exact ⟨Nat.add_lt_add_right a.1 _,a.2⟩

theorem phase (i : Nat) : arrive P v i%7=East.tick P v i%7 := by
  have z := Walker.follows (Latch.Duo.program P) (tape v) i (Latch.Duo.live h i)
  have e : East.opening P v i=launch (3*i) (Fifo.line (Latch.Duo.program P) (tape v) i)+skip (3*i) false := by
    rw [East.opening,TrackOrigin.agrees _ _ (Latch.Duo.live h i),z.1]
  rw [arrive,time,date _ (Latch.Duo.live h),East.clock,e,
    show (clock P v).P=period (Latch.Duo.program P) (tape v) from rfl,bigger,Nat.mul_right_comm,
    Nat.mul_add (TrackOrigin.board _ _).P]
  have a := Resume.phase (clock P v) (3*i)
  have b : 7∣(TrackOrigin.board (Latch.Duo.program P) (tape v)).P*Resume.wait (clock P v) (3*i) :=
    Nat.dvd_mul_left_of_dvd (by omega) _
  unfold East.gate
  omega

theorem routed : ∃f,Wheel.Routed (pulses P v true 0) (stream P v) f := by
  classical
  let f (u : Nat) := if a : ∃i,East.tick P v i=u then arrive P v (Classical.choose a) else 0
  have actual (i : Nat) : f (East.tick P v i)=arrive P v i := by
    have z : ∃j,East.tick P v j=East.tick P v i := ⟨_,rfl⟩
    have a := Classical.choose_spec z
    have v : Classical.choose z=i := by
      rcases Nat.lt_trichotomy (Classical.choose z) i with b|b|b
      · have := East.rising h b;omega
      · exact b
      have := East.rising h b;omega
    dsimp only [f]
    rw [dif_pos z,v]
  refine ⟨f,?_,?_,?_⟩
  · intro a b g k l
    obtain ⟨i,_,rfl⟩ := (Wheel.origin ..).mp g
    obtain ⟨j,_,rfl⟩ := (Wheel.origin ..).mp k
    have z : i<j := by
      rcases Nat.lt_trichotomy i j with m|rfl|m
      · exact m
      · omega
      have := East.rising h m;omega
    rw [actual,actual]
    exact (ordered h z).1
  · intro a e
    obtain ⟨i,_,rfl⟩ := (Wheel.origin ..).mp e
    rw [actual,phase h]
  intro u
  constructor
  · rintro ⟨i,b,rfl⟩
    rw [read h] at b
    exact ⟨_,(Wheel.origin ..).mpr ⟨i,b,rfl⟩,actual i⟩
  rintro ⟨a,k,rfl⟩
  obtain ⟨i,b,rfl⟩ := (Wheel.origin ..).mp k
  exact ⟨i,(read h i).trans b,(actual i).symm⟩

open TagRelay.Apex.Beacon.Long (test count)
theorem receiver (t : Tuned P) (s : ¬H → Latch.Edge.Last P v)
    (feed : Pendulum.Supplies (row P v) (stream P v)) (dense : Bool) :
    (∃u,test TagRelay.Apex.Beacon.Long.count dense (row P v) u) ↔ H := by
  obtain ⟨_,e⟩ := routed h
  exact (Pendulum.read (armed P v) (by decide) e (grid P v) feed dense).trans
    (Wheel.criterion t h s true)

end Duo

end Rule30.DoubleRelay.Bobbin.Track.Post.Reader
