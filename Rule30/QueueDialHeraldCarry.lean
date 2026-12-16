import Rule30.QueueDialHeraldTrain

/-! A site east of the probe stays shielded even if the entire western history is replaced. The probe controls the arrival bit unconditionally. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Herald
open Pulse (Word)
open Fast (Clock raw shape)
open Ruler (frame)
open Flare.Focus.Path (live)
open Binary (age parse Move elapsed)
open DoubleRelay.Bobbin
open DoubleRelay.Bobbin.Track (machine thin)
open DoubleRelay.Bobbin.Track.Timing (ten warning)
open QueueVeto.FuseTrack (Trial Ready)
open TrackSignal (atRank)
local notation "program" => TrackSignal.table
local notation "tapeAt" => HiddenTile.Ivy.Fifo.line
local notation "input" => Weave.input
set_option maxRecDepth 4200
set_option maxHeartbeats 180000
open Portal (Test)
local notation "vote" => ForwardLoom.Bobbin.Dispatch.parity
local notation "FT" => QueueVeto.FuseTrack.Trial

open ForwardLoom.B67.Parity (leaves tile stride cost choose)
open Portal (mirror generated gated prepared rank)
local notation "pulse" => ForwardLoom.B67.Parity.Pulse
local notation "fits" => ForwardLoom.B67.Parity.Fits
local notation "zeros" => Track.Z
local notation "chooseBit" => ForwardLoom.B67.Parity.code
open Factor (Device)

private theorem send (x y : Row) (i : Int) (d : Nat)
    (g : ∀j>i,y j=x j) (s : run x d (i+↑d)=x i) : run y d (i+↑d)=y i := by
  by_cases t : y i=x i
  · have r : ∀j≥i,y j=x j := by
      intro j b
      rcases (show i=j ∨ i<j by omega) with l|l
      · subst j;exact t
      exact g j l
    exact (Ruler.same r d i (Int.le_refl _)).trans (s.trans t.symm)
  have f := (show Rightmost y x i from ⟨t,g⟩).after d
  have r : run y d (i+↑d)≠x i := by rw [←s];exact f.1
  cases e : x i <;> rw [e] at r t <;> cases u : y i <;> rw [u] at t <;>
    cases z : run y d (i+↑d) <;> rw [z] at r <;> simp_all

variable (a : Device)

theorem arrives (h : a.Valid) (e : a.x.length%2=0) {n : Nat} (l : 4*n≤a.U)
    (y : Row) (g : ∀j>point a n,y j=run a.seed (tick a n) j) :
    run y (a.ticks-tick a n) a.site=y (point a n) := by
  have d := (window a h l).2
  have u : a.ticks=tick a n+(a.ticks-tick a n) := by omega
  have r : point a n+↑(a.ticks-tick a n:Nat)=a.site := by
    unfold point Factor.Device.pin;omega
  have z : run (run a.seed (tick a n)) (a.ticks-tick a n) (point a n+↑(a.ticks-tick a n:Nat))=
      run a.seed (tick a n) (point a n) := by
    rw [←run_add,←u,r,sample a h e];rfl
  rw [←r]
  exact send _ _ _ _ g z

theorem follows (h : a.Valid) (e : a.x.length%2=0) {n m : Nat} (l : n<m)
    (y : Row) (g : ∀j>point a n,y j=run a.seed (tick a n) j) :
    run y (tick a m-tick a n) (point a m)=y (point a n) := by
  have d := spaced a l
  have u : tick a m=tick a n+(tick a m-tick a n) := by omega
  have r : point a n+↑(tick a m-tick a n:Nat)=point a m := by unfold point;omega
  have z : run (run a.seed (tick a n)) (tick a m-tick a n) (point a n+↑(tick a m-tick a n:Nat))=
      run a.seed (tick a n) (point a n) := by
    rw [←run_add,←u,r,sample a h e,sample a h e]
  rw [←r]
  exact send _ _ _ _ g z

end Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Herald
