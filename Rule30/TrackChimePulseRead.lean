import Rule30.TrackChimePulseWing

/-! An online observer whose data test is always the same pair of
samples from one vertical column. The coordinates still come from a
moving clock and a finite calculation using earlier observed bits. -/
namespace Rule30.TrackChime.Pulse
open Rotor.Front.Pair.Compass.Queue
open HiddenTile.Ivy.Fifo (Word)
open TrackUniform (gate retry)
open DoubleRelay.Bobbin.Track hiding frame
open ForwardLoom.Spur
open Walker (Hands)
open Cycle (Board)
set_option Elab.async false
set_option maxHeartbeats 1400000

variable {P w : Word} {H : Prop} (a : Board P w) (m : Nat)

def safe (i k : Nat) := a.d+147849216+k≤3*i+1+12*m
def wide := a.d+147849216≤12*m

theorem openRay (i k : Nat) (p : safe a m i k) :
    ray a m i+↑(146800640+k:Nat)≤ -1048576 := by
  have := a.depth (3*i+1+12*m)
  unfold safe at p
  unfold ray
  omega

def look (i : Nat) (v : Hands) :=
  let t := due P w i v*scale m
  broken a.x (t+146800640) (column t (ray a m i) 146800640)

def schedule : Nat → Hands
  | 0 => ⟨0,3*(TrackTriplet.init w).length⟩
  | i+1 =>
    let v := schedule i
    Walker.advance (Latch.table P) i v (look a m i v)

def tick (i : Nat) := due P w i (schedule a m i)*scale m
def cross (i : Nat) := tick a m i+146800640
def site (i : Nat) := column (tick a m i) (ray a m i) 146800640
def bit (i : Nat) := broken a.x (cross a m i) (site a m i)

variable (h : Latch.Emitter P w H) (g : Octet.Armed a.x) (l : wide a m)
include h g l

theorem readAt (i : Nat) :
    look a m i (TrackTriplet.arm P w i)=TrackTriplet.samples P w i := by
  have v : safe a m i 0 := by unfold safe;unfold wide at l;omega
  exact crossing g (capture a h m i) (openRay a m i 0 v) (by decide)

theorem follows (i : Nat) :
    schedule a m i=TrackTriplet.arm P w i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [schedule]
    rw [ih,readAt a m h g l]
    rfl

theorem signal (i : Nat) :
    Signal a.x (tick a m i) (ray a m i) (TrackTriplet.samples P w i) := by
  rw [tick,follows a m h g l]
  exact capture a h m i

theorem read (i : Nat) : bit a m i=TrackTriplet.samples P w i := by
  change look a m i (schedule a m i)=_
  rw [follows a m h g l,readAt a m h g l]

theorem date (i : Nat) : tick a m i=
    (gate P w).P*(TrackTriplet.first w+TrackTriplet.moment P w i+retry i)*scale m := by
  rw [tick,follows a m h g l,dated]

theorem silent (i k s : Nat) (p : safe a m i k) (u : 73400320≤s) (v : s<146800640+k) :
    broken a.x (tick a m i+s) (site a m i+↑k)=false := by
  have e := steady g (signal a m h g l i) (openRay a m i k p) u v
  rw [site,column]
  rw [column,Int.natCast_add,←Int.add_assoc] at e
  exact e

theorem train (i k : Nat) (p : safe a m i k) :
    broken a.x (cross a m i+k) (site a m i+↑k)=TrackTriplet.samples P w i := by
  have e := crossing g (signal a m h g l i) (openRay a m i k p) (by omega)
  rw [cross,site,column,Nat.add_assoc]
  rw [column,Int.natCast_add,←Int.add_assoc] at e
  exact e


end Rule30.TrackChime.Pulse
