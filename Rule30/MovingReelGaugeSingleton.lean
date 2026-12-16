import Rule30.MovingReelGaugeCheck
import Rule30.DoubleRelayBobbinTrackSingleton

/-!
A receiver for a supplied raw command with a high head. The old head
is the only high exactly when every following bit fails to set the
register. There is no external timing condition on the detector.
-/
namespace Rule30.MovingReel.Gauge
open HiddenTile.Ivy.Fifo (Word)
open Rotor.Front.Pair.Compass.Growth.Counter.Stop (detector)
open DoubleRelay.Bobbin.Track (boundary machine Approaches Singleton)
open DoubleRelay.Bobbin.Track.Shape (highs)
open DoubleRelay.Bobbin.Weave (Stops)

def loadHead {q : CTS.Program} (c : CTS.Config q) := seed c.tape.tail

theorem one (v : Word) : highs (true::v)=1 ↔ true∉v := by
  have e : highs (true::v)=highs v+1 := rfl
  rw [e,Nat.add_right_cancel_iff]
  clear e
  induction v with
  | nil => simp [highs]
  | cons b v ih =>
    cases b
    · exact ih.trans (by simp)
    simp [highs]

theorem highHead {q : CTS.Program} {c : CTS.Config q} (h : c.tape.head?=some true) :
    heard (loadHead c) (143*c.tape.tail.length+163) (highs c.tape=1) := by
  rw [loadHead]
  cases e : c.tape with
  | nil => rw [e] at h;contradiction
  | cons b t =>
    rw [e] at h
    rw [show b=true from Option.some.inj h,one]
    exact report t

def Encounter (P u : Word) :=
  ∃j,let y := iterateSource CTS.next (boundary P u) j
     y.tape.head?=some true ∧ detector.eventually (loadHead y)

theorem encounter {P u : Word} (a : Approaches P u) (h : P≠[]) :
    Encounter P u ↔ Stops (machine P).compile (false,u) := by
  constructor
  · rintro ⟨j,f,g⟩
    exact (a.single h).mp ⟨j,(highHead f).correct.mp g⟩
  intro b
  obtain ⟨j,g⟩ := (a.occurs (List.length_pos_iff.mpr h)).mpr b
  refine ⟨j,?_⟩
  dsimp only
  rw [g]
  refine ⟨rfl,?_⟩
  exact (highHead (c:=DoubleRelay.Bobbin.Track.pulse P) rfl).correct.mpr rfl

end Rule30.MovingReel.Gauge
