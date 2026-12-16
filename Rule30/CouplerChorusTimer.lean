import Rule30.CouplerChorusResult

/-! Replace the second column by a delay counted from the first
high of the receiver itself. The delay depends on the raw header
and the rank. It is common to all input tapes and all echoes of
this rank. -/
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

def Local (x : Row) (s : Int) (δ : Nat) :=
  ∃t, Wake x s t ∧ Hear (run x (t+δ)) s

variable (P u : Word) (j n : Nat)

def waitTicks := (Queue.Fast.raw (prog P)).length+2+13*hops (span P j)

theorem cheap : (Queue.Fast.raw (prog P)).length≤(clock P).P := by
  let w := Queue.Fast.raw (prog P)
  rw [show (clock P).P=(Current.ref P).P from rfl,
    Current.ref,Queue.Flare.Focus.power,Queue.Flare.Focus.orderOf]
  have t : w.length+2-3+1<2^(w.length+2-3+1) := Nat.lt_two_pow_self
  unfold w at t
  omega

theorem large (h : 67≤j) : (clock P).P+200≤period P j := by
  have e : 201≤2^rank j := Nat.le_trans (by decide : 201≤2^8)
    (Nat.pow_le_pow_right (by decide) (by unfold rank;omega))
  have q := Nat.mul_le_mul_left (clock P).P e
  have l := (clock P).positive
  rw [period]
  omega

theorem ready (h : 67≤j) : waitTicks P j≤time P u j n := by
  have l := large P j h
  have s := slow P u j n
  have q := (Current.geometry _ (Current.enough (P:=P) h)).2.2.1
  have r := reach P j
  have p := cheap P
  unfold waitTicks
  omega

theorem atStation (h : 67≤j) :
    Wake ((Current.encode P).row u) (station P u j n) (time P u j n-waitTicks P j) := by
  let t := time P u j n-waitTicks P j
  let i := east P+Current.offset P u
  have v : station P u j n=i+↑t := by
    have e := ready P u j n h
    unfold station pin i east t
    unfold waitTicks at *
    omega
  have a : ∀k>i,Current.setup P u k=false := by
    intro k r
    apply Current.east
    unfold Current.endAt
    unfold i east at r
    omega
  have z : Current.setup P u i=true := by
    rw [Current.setup,Queue.Flare.Mill.slide,Current.origin,
      show i+ -Current.offset P u=east P by unfold i;omega,
      Clock.fixed _ _ _ (by rw [show (clock P).d=0 by rfl];unfold east;omega)]
    exact led P
  rw [Current.installed,v]
  refine ⟨(Pulse.dark a t).1.trans z,?_⟩
  intro r l
  have w := (Pulse.dark a r).2 (i+↑t-↑r) (by change r<t at l;omega)
  rw [Ruler.frame,Int.sub_add_cancel] at w
  exact w

theorem localTest (h : 67≤j) :
    Local ((Current.encode P).row u) (station P u j n) (waitTicks P j) ↔
      Current.Heard P u j n 0 := by
  have a := atStation P u j n h
  rw [Current.Heard,run,line]
  constructor
  · rintro ⟨t,l,y⟩
    rw [unique l a,Nat.sub_add_cancel (ready P u j n h),Current.installed] at y
    exact y
  intro y
  refine ⟨_,a,?_⟩
  rw [Nat.sub_add_cancel (ready P u j n h),Current.installed]
  exact y

end Rule30.Coupler.Chorus
