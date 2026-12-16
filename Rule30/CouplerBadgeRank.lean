import Rule30.CouplerBadgeResult

/-! Real command durations and physical tap geometry after
attaching the short input record. -/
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

def label (P u : Word) := panel (prog P) u
def span (P : Word) (j : Nat) := (-1-(clock P).tap (rank j)).toNat

theorem spanEq (P : Word) (j : Nat) : -1-↑(span P j)=(clock P).tap (rank j) ∧ rank j≤span P j := by
  have g := far P (rank j)
  unfold span
  omega

theorem enough {P : Word} {j : Nat} (h : 67≤j) : 200≤span P j := by
  have g := (spanEq P j).2
  unfold rank at g
  omega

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
  rw [←view]
  unfold line pin time
  apply congrArg (run _ _)
  omega

theorem retained (k : Nat) (e : 2^(rank j+k+1) ∣ epoch u+stamp P u j n) :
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

end Rule30.Coupler.Badge
