import Rule30.CouplerStampOrbit

/-! Physical clocks and tap ranks belong to the extended
frame. Logical launch numbers and the skipped slot durations
belong to the original raw table. -/
namespace Rule30.Coupler.Stamp
open HiddenTile.Ivy.Fifo (Word)
open DoubleRelay.Bobbin
open Rotor.Front.Pair.Compass hiding bit east
open Queue (launch)
open Queue.Fast (Clock)
open Queue.Flare (Base bit)
open QueueVeto.FuseLine (live pulse First)
open Return (prog)
open Beacon (Fires)
open Current (yard setup encode clock epoch boot offset)
open QueueVeto.FuseLine (path front ribbon)
open Queue.Flare (center phase same)
open Queue.Flare.Mill (slide slideRun)
open Center.Reverse (word short)
open Ruler (frame)
set_option maxHeartbeats 410000
set_option maxRecDepth 6200
set_option Elab.async false
open Queue.Fast (raw)
open Queue.Flare.Focus (rawOrigin power room orderOf)
open Chorus (east led)
open Seal (leader tail label code tip record)
open Track.Shape (payload_length)
open Current (stamp span hops Hear spanEq slope carried stopped enough date Range place openPin)
open Surge (rank scale)

variable (P u : Word) (j n : Nat)


def time := (clock (label P u)).P*stamp P u j n
def line := run (setup (label P u) u) (time P u j n)
def pin := -1+offset (label P u) u+↑(time P u j n)

def station := pin P u j n-13*↑(hops (span (label P u) j))
def refRow : Row := fun i => yard (label P u) (i-pin P u j n-1)

theorem pinLow : live (refRow P u j n) (pin P u j n) := by
  constructor
  · intro i h
    rw [refRow,(openPin (label P u)).1 _ (by omega)]
    apply congrArg bit;omega
  rw [refRow,Int.sub_self,show (0:Int)-1= -1 by decide]
  exact (openPin (label P u)).2

theorem align (i : Int) :
    line P u j n i=(clock (label P u)).row (epoch u+stamp P u j n) (i-pin P u j n-1) := by
  rw [←place]
  unfold line pin time
  apply congrArg (run _ _)
  omega

theorem range (k : Nat) (e : 2^(rank j+k+1) ∣ epoch u+stamp P u j n) :
    Range (line P u j n) (refRow P u j n) (pin P u j n) (span (label P u) j+k) := by
  intro i l
  have v := slope (label P u) (rank j) (k+1)
  rw [←Nat.add_assoc] at v
  have z := (spanEq (label P u) j).1
  have h : (clock (label P u)).tap (rank j+k+1)<i-pin P u j n-1 := by omega
  obtain ⟨m,a⟩ := e
  have t := (clock (label P u)).periodic 0 _ m _ h
  rw [Nat.zero_add,Clock.zero] at t
  rw [align,a,t]
  rfl

theorem fault (m : Nat)
    (e : epoch u+stamp P u j n=scale j*m+2^(rank j)) :
    Rightmost (line P u j n) (refRow P u j n) (pin P u j n-↑(span (label P u) j)) := by
  have b := (spanEq (label P u) j).1
  have g := (clock (label P u)).front (scale j*m) (rank j)
  have a : 2^(rank j+1)∣scale j*m := Nat.dvd_mul_right_of_dvd
    (Nat.pow_dvd_pow 2 (by unfold rank;omega : rank j+1≤3*j+3)) _
  obtain ⟨q,w⟩ := a
  have r (i : Int) (l : (clock (label P u)).tap (rank j)≤i) :
      (clock (label P u)).row (scale j*m) i=yard (label P u) i := by
    have d := (clock (label P u)).decrease (rank j)
    have t := (clock (label P u)).periodic 0 (rank j+1) q i (by omega)
    rw [Nat.zero_add,Clock.zero,←w] at t
    exact t
  constructor
  · rw [align,e,refRow,show pin P u j n-↑(span (label P u) j)-pin P u j n-1=
      (clock (label P u)).tap (rank j) by omega,←r _ (Int.le_refl _)]
    exact g.1
  intro i l
  rw [align,e,g.2 _ (by omega),r _ (by omega)]
  rfl

end Rule30.Coupler.Stamp
