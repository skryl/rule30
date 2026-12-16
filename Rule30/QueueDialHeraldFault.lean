import Rule30.QueueDialHeraldCompiled

/-! A diagnostic change at any early echo flips the late bit and invalidates every subsequent genuine command at its normal date. -/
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

private theorem low (U k : Nat) (w : Word) : Portal.stamp U k w%2^(k+1)=2^k := by
  obtain ⟨y,e⟩ := Portal.digit U k w
  rw [e,Binary.digit]

private theorem denied {x : Row} {c : Clock} {t U j d : Nat} {u : Word}
    (h : c.E+t=Portal.stamp U j u) (g : Rightmost x (c.row t) (c.tap d))
    (l : d≤j) (m : Nat) (v : Word) : Portal.probe U c m x j v=false := by
  apply Bool.eq_false_iff.mpr
  intro a
  let b := Binary.bits c m j v
  let s := c.offset (Portal.stamp U j v) b
  have e : c.check (c.row s) (Portal.stamp U j v) (j+1)=true := by
    have z : 2^(j+1)∣2^b := Nat.pow_dvd_pow 2 (by unfold b Binary.bits;omega)
    rw [c.test,←Nat.mod_mod_of_dvd (c.E+s) z]
    unfold s
    rw [c.offset_age,Nat.add_mul_mod_self_left,Nat.mod_mod_of_dvd _ z]
  have f : c.check (c.row t) (Portal.stamp U j v) (j+1)=true := by
    rw [c.test,h,low,low]
  have p := c.decreasing (show d<j+1 by omega)
  have q := c.decreasing (show d<b by unfold b Binary.bits;omega)
  have k : c.tap d≤c.d := by unfold Fast.Clock.tap;omega
  have z : c.matchesAt x (c.row s) b=true := a
  exact g.1 ((((c.band ..).mp z _ q k).trans ((c.band ..).mp e _ p k)).trans
    ((c.band ..).mp f _ p k).symm)

variable (a : Device)
def edited (n : Nat) := Flare.Copy.flip (run a.seed (tick a n)) (point a n)
def altered (n t : Nat) : Row := fun i => run (edited a n) (t-tick a n) (i+↑t)

theorem fault (n t : Nat) (l : tick a n≤t) :
    Rightmost (altered a n t) (frame a.seed t) a.pin := by
  have e : Rightmost (edited a n) (run a.seed (tick a n)) (point a n) := by
    refine ⟨by simp [edited,Flare.Copy.flip],?_⟩
    intro i g
    rw [edited,Flare.Copy.flip,if_neg (by omega)]
  have y := e.after (t-tick a n)
  rw [←run_add,Nat.add_sub_of_le l,show point a n+↑(t-tick a n:Nat)=a.pin+↑t by unfold point;omega] at y
  exact ⟨y.1,fun i g => y.2 _ (by omega)⟩

theorem reversed (h : a.Valid) {n : Nat} (l : 4*n≤a.U) :
    run (edited a n) (a.ticks-tick a n) a.site=(!a.voltage) := by
  have y := (fault a n a.ticks (Nat.le_of_lt (window a h l).2)).1
  rw [altered,frame,show a.pin+↑a.ticks=a.site by unfold Factor.Device.pin;omega] at y
  exact Bool.eq_not_of_ne y

def instant (j : Nat) := a.period*(a.pre+Portal.timing a.scale (program a.P) (input a.W) j)

theorem disrupted (h : a.Valid) {n : Nat} (l : 4*n≤a.U) (j : Nat) (k : a.k+1≤j)
    (v : live (program a.P) (input a.W) j) (m : Nat) (w : Word) :
    Portal.probe a.scale a.runner m (altered a n (instant a j)) j w=false := by
  have y : a.next≤Portal.timing a.scale (program a.P) (input a.W) j := by
    rcases Nat.eq_or_lt_of_le k with z|z
    · rw [←z];exact Nat.le_refl _
    have r := Binary.earlier a.loaded rfl v z
    apply Nat.add_le_add (Nat.le_of_lt r)
    exact Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) k)
      (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ k))
  have t : a.ticks≤instant a j := Nat.le_trans (Nat.le_of_lt (a.realTime h).2)
    (Nat.mul_le_mul_left _ (Nat.add_le_add_left y _))
  have r := fault a n _ (Nat.le_trans (Nat.le_of_lt (window a h l).2) t)
  rw [instant,←a.visit,←a.tap] at r
  exact denied (Portal.reaches a.scale (c:=a.runner) rfl v) r k m w

end Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Herald
