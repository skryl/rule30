import Rule30.CouplerBadgeSend

/-! The actual pulse receiver always lies beyond the initial
eastern edge. Its wake-to-arm delay depends on the header and
rank only, with no dependence on the unknown launch date. -/
namespace Rule30.Coupler.Badge
open HiddenTile.Ivy.Fifo (Word)
open Rotor.Front.Pair.Compass hiding bit east
open Queue.Fast (Clock)
open Ruler (frame)
open QueueVeto.Stride (density oddPart)
set_option maxHeartbeats 340000
set_option maxRecDepth 5200
set_option Elab.async false
open Queue.Flare.Mill (slide slideRun)
open Chorus (Wake)
open Queue.Flare.Focus (train rawOrigin age aged agedLoaded)
open Queue.Fast (raw)
open Queue.Flare (Base bit)
open QueueVeto.FuseLine (live)
open DoubleRelay.Bobbin
open Return (prog)
open Current (epoch)
open Current (stamp hops Hear carried stopped date Range)
open Surge (rank scale)
open Beacon (Fires)

open Chorus (testAt speed scar)

variable (P : Word) (j : Nat)

def period := (clock P).P*2^rank j

theorem reach : 2*span P j≤370+3*period P j := by
  have z := scar (openPin P) (Queue.Flare.Focus.orderOf P+rank j)
  have u : period P j=2^(Queue.Flare.Focus.orderOf P+rank j) := by
    rw [period,show (clock P).P=(ref P).P from rfl,
      ref,Queue.Flare.Focus.power,Nat.pow_add]
  have e : testAt (period P j)≤(clock P).tap (rank j) := by
    apply Int.le_of_not_gt
    intro l
    have q := ((clock P).change (rank j)).2 _ l
    rw [Clock.row,←period,show (clock P).x=yard P from rfl,u] at q
    exact z q
  have y := (spanEq P j).1
  have h := (speed (period P j)).1
  omega


theorem large (h : 67≤j) : P.length+200≤period P j := by
  have e : 201≤2^rank j := Nat.le_trans (by decide : 201≤2^8)
    (Nat.pow_le_pow_right (by decide) (by unfold rank;omega))
  have q := Nat.mul_le_mul_left (clock P).P e
  have l := (clock P).positive
  have p : P.length≤(clock P).P := by
    rw [show (clock P).P=(ref P).P from rfl,ref,Queue.Flare.Focus.power,Queue.Flare.Focus.orderOf]
    have t : P.length+2-3+1<2^(P.length+2-3+1) := Nat.lt_two_pow_self
    omega
  unfold period
  omega

variable (u : Word) (n : Nat)

def lag := (label P u).length+2+13*hops (span (label P u) j)

theorem slow : 3*period (label P u) j≤2*time P u j n := by
  have k : 3*2^rank j=2*Queue.skip (3*j) false := by
    rw [rank,Queue.skip,if_neg (by decide),Nat.pow_succ]
    omega
  rw [period,time,Nat.mul_left_comm 3,Nat.mul_left_comm 2 (clock (label P u)).P,k]
  apply Nat.mul_le_mul_left
  unfold stamp Surge.mark
  omega

theorem ready (h : 67≤j) : lag P j u≤time P u j n := by
  have l := large (label P u) j h
  have s := slow P j u n
  have q := (Current.geometry _ (enough (P:=label P u) h)).2.2.1
  have r := reach (label P u) j
  unfold lag
  omega

theorem crossing : station P u j n+↑(lag P j u)=tip (prog P) u+↑(time P u j n) := by
  unfold station pin tip endAt lag label
  omega

end Rule30.Coupler.Badge
