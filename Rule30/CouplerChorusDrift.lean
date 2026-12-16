import Rule30.CouplerChorusLimit

/-! The first receiver for a late trial must be far to the
east. The same location then has time to see each full packet
before the next certified departure. -/
namespace Rule30.Coupler.Chorus
open HiddenTile.Ivy.Fifo (Word)
open DoubleRelay.Bobbin
open Rotor.Front.Pair.Compass hiding bit
open Queue (launch)
open Queue.Fast (Clock raw)
open Queue.Flare (Base bit)
open QueueVeto.FuseLine (live pulse First)
open Return (prog)
open Beacon (Fires)
open Surge (mark scale rank)
open Current (clock line pin time stamp span epoch station hops Hear Report range)
open QueueVeto.FuseLine (relay)
set_option maxHeartbeats 410000
set_option maxRecDepth 6200
set_option Elab.async false

variable (P u : Word) (j n i : Nat)

theorem slow : 3*period P j≤2*time P u j n := by
  have k : 3*2^rank j=2*Queue.skip (3*j) false := by
    rw [rank,Queue.skip,if_neg (by decide),Nat.pow_succ]
    omega
  rw [period,time,Nat.mul_left_comm 3,Nat.mul_left_comm 2 (clock P).P,k]
  apply Nat.mul_le_mul_left
  unfold stamp mark;omega

theorem lower (h : 67≤j) :
    2*↑(time P u j n)≤3*station P u j n+208 := by
  have a := (Current.geometry _ (Current.enough (P:=P) h)).2.2.1
  have b := reach P j
  have c := slow P u j n
  unfold station pin Current.offset
  omega

theorem addressed (h : 67≤j) (b : Int) (l : station P u j n≤b) :
    time P u j n≤((3*b+208)/2).toNat := by
  have q := lower P u j n h
  omega

theorem more (S q : Nat) (e : 0<S) :
    180+S+39*(S*q)<13*(S*(q+2^power S q)) := by
  have l : 16≤2^power S q := Nat.pow_le_pow_right (by decide : 0<2)
    (by unfold power;omega : 4≤power S q)
  have w : 39*(S*q)+79<2^power S q := by
    rw [Nat.add_comm];exact Nat.lt_two_pow_self
  have v := Nat.mul_le_mul_left S l
  have y := Nat.le_mul_of_pos_left (2^power S q) e
  rw [Nat.mul_add]
  omega

theorem separate (h : 67≤j) :
    arrive P u j n i<start P u j n (i+1) := by
  have z := estimate P j h
  have t := more _ (stepCount (stride P j) i) (positive P j)
  rw [receipt,begins,shift,shift,delay,delay,stepCount]
  omega

end Rule30.Coupler.Chorus
