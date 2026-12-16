import Rule30.DoubleRelayBobbinTrackTimingTaps
import Rule30.DoubleRelayBobbinTrackTimingPhase

/-! At a genuine command, twenty-four moving probes suffice for a
phase-independent preterminal signal. No recognition of launch times
or physical transport to a stationary receiver is assumed here. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Timing
open HiddenTile.Ivy.Fifo (Word)
open Rotor.Front.Pair.Compass hiding after bit
open Queue.Fast (Clock)
open Queue.Binary (age body Loaded)
open TrackSignal (Route table atRank)
set_option Elab.async false

variable {P w : Word} {c : Clock} {j t : Nat}
    (hP : 0<P.length) (g : Loaded c (table P)) (e : c.E=age 0 (Weave.input w))

include g e in
theorem launch (r : Route P c j t) (k target s : Nat) :
    test c t j k target s=true ↔ body (atRank P w j).tape%2^k=target%2^k := by
  obtain ⟨a,rfl⟩ := (TrackSignal.route g e _ _).mp r
  exact exact_test k target s (Queue.Binary.reaches e a).2.1

include g e in
theorem twenty (r : Route P c j t) (ph : (atRank P w j).phase.val=6) (s : Nat) :
    test c t j 20 1024 s=true ↔ atRank P w j=pulse P := by
  rw [launch g e r,show 1024%2^20=1024 by decide,signature P w j ph]
  have a : (atRank P w j).phase=⟨6,by change 6<8;decide⟩ := Fin.ext ph
  constructor
  · intro b
    calc
      _ = CTS.Config.mk (atRank P w j).phase (atRank P w j).tape := rfl
      _ = pulse P := by rw [a,b];rfl
  intro b
  rw [b]
  rfl

include hP g e

theorem precursor (r : Route P c j t) (s : Nat) :
    test c t j 24 1024 s=true ↔ atRank P w j=pulse P ∨ atRank P w j=warning P := by
  rw [launch g e r,show 1024%2^24=1024 by decide,phaseFree _ _ hP]

theorem forecast (r : Route P c j t) (s : Nat) (a : test c t j 24 1024 s=true) :
    Ends (boundary P w) (j+10) ∨ Ends (boundary P w) (j+30) :=
  either_deadline _ _ hP j ((launch g e r _ _ _).mp a)

theorem occurs (h : Approaches P w) (s : Nat) :
    (∃j t,Route P c j t ∧ test c t j 24 1024 s=true) ↔
      Weave.Stops (machine P).compile (false,w) := by
  constructor
  · rintro ⟨j,t,r,z⟩
    rcases forecast hP g e r s z with a|a <;> exact a.terminal
  intro d
  obtain ⟨k,b⟩ := (h d).last10 hP
  have live := (h.ten hP k).mp b
  have r : Route P c k (Queue.Binary.elapsed (table P) (Weave.input w) k) :=
    (TrackSignal.route g e k _).mpr ⟨fun i l z => by have := (live i).mp z;omega,rfl⟩
  exact ⟨_,_,r,(precursor hP g e r s).mpr (.inl b)⟩

end Rule30.DoubleRelay.Bobbin.Track.Timing
