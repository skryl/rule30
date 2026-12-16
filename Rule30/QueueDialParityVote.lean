import Rule30.QueueDialParitySweeps

/-! At the target rank all the parity computation has occurred. Odd inputs expose the second ten-letter warning and even inputs are recurrent. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Parity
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
local notation "payload" => Duplex.P
local notation "image" => Track.emit payload


def tape (x : Word) := (atRank payload (source x) (rank x)).tape

variable {n : Nat} {x : Word}

theorem ballot (h : Fits n x) :
    tape x=(atRank payload (grow (layout x)) (Duplex.rank (grow (layout x)))).tape := by
  rw [tape,←splitRank h,formed h]

theorem vote (h : Fits n x) : (tape x).head?=some (odd x) := by
  rw [ballot h,Duplex.vote (fitsBlock h),Bool.xor_false]

theorem moving (h : Fits n x) : live (program payload) (input (source x)) (rank x+1) := by
  intro i l e
  have y : (atRank payload (source x) i).tape=[] := e
  have z := Track.Timing.sticky y (rank x-i)
  rw [atRank,←Code.plus,Nat.add_sub_of_le (by omega : i≤rank x)] at z
  have f := vote h
  rw [tape,atRank,z] at f;contradiction

theorem stops (h : Fits n x) :
    Weave.Stops (machine payload).compile (false,source x) ↔ odd x=true := by
  rw [Track.shifted _ _ 2,source,enters,Duplex.stops (fitsBlock h)]
  cases odd x <;> decide

theorem ending (h : Fits n x) (p : odd x=true) :
    tape x=ten ∧ Track.Ends (Track.boundary payload (source x)) (rank x+10) := by
  have r := fitsBlock h
  rw [p] at r
  have z := Duplex.positiveVote (a:=true) r
  refine ⟨(ballot h).trans z.2,?_⟩
  have u : atRank payload (source x) (rank x-20)=warning payload := by
    have e : 20≤Duplex.rank (grow (layout x)) := by unfold Duplex.rank;omega
    rw [←splitRank h,Nat.add_sub_assoc e,formed h,z.1]
  have y := (Track.warn_ends Duplex.positive).earlier
    (x:=Track.boundary payload (source x)) (j:=rank x-20) u (by decide)
  have := big h
  rwa [show rank x-20+30=rank x+10 by unfold rank;omega] at y

theorem small (h : Fits n x) : Binary.body (tape x)<36028797018963968 := by
  have y := Tempo.balance (fitsBlock h)
  rw [Tempo.stamp] at y
  have z := Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos _) y
  rw [Tempo.scale,(Duplex.inputs (fitsBlock h)).1,(Duplex.inputs (fitsBlock h)).2,Tempo.spacing] at z
  rw [ballot h]
  cases d : odd x <;> simp only [d,Bool.not_true,Bool.not_false,Bool.toNat_true,Bool.toNat_false] at z <;> omega

end Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Parity
