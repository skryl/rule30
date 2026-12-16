import Rule30.QueueVetoFuseTrackClock
import Rule30.TrackVoltageEcho

/-! For a supplied trial, authenticate the contact using the
installed queue. A continuously listening three-bit column suffices
on an authentic length-ten command. The hypotheses on the trial
are external; the receiver itself has no command clock. -/
namespace Rule30.QueueVeto.FuseTrack
open Rotor.Front.Pair.Compass hiding after bit
open Queue.Flare (Base same inspect interior)
open Queue.Flare.Mill (slide slideRun)
open Queue.Fast (Clock)
open Queue.Binary (age body)
open HiddenTile.Ivy.Fifo (Word)
open DoubleRelay.Bobbin
open Ruler (frame)
open TrackSignal
open Quick.Seven.Library.Steer.Back (repair restore)
set_option maxRecDepth 8192
set_option Elab.async false

open Queue.Flare.Focus.Path (live)
open Track.Timing (ten)

namespace Trial
variable (a : Trial)

def Genuine := Route a.P a.clock a.j a.u
def tape := (atRank a.P a.w a.j).tape
def Heard := ∃ t,FuseLine.pulse a.seed 0 t

theorem certified :
    a.Genuine ↔ live (table a.P) (Weave.input a.w) a.j ∧
      a.u=Queue.Binary.elapsed (table a.P) (Weave.input a.w) a.j :=
  route a.loaded (show a.clock.E=age 0 (Weave.input a.w) from rfl) _ _

theorem state (h : a.Genuine) :
    a.epoch+a.u=age a.j a.tape := by
  obtain ⟨l,p⟩ := a.certified.mp h
  rw [p]
  exact (Queue.Binary.reaches (c:=a.clock)
    (show a.clock.E=age 0 (Weave.input a.w) from rfl) l).2.1

theorem rawTap :
    frame (a.clock.row a.u) (a.clock.P*2^a.j) (a.clock.tap (a.j+1))=
      run a.seed a.ticks a.site := by
  rw [a.tap,←Clock.add]
  change frame a.seed a.ticks a.pin=_
  rw [frame,pin,Int.sub_add_cancel]

theorem seen (h : a.Genuine) :
    frame (a.clock.row a.u) (a.clock.P*2^a.j) (a.clock.tap (a.j+1))=a.tape.headD true :=
  a.rawTap.trans (a.contact _ (a.state h))

theorem arrival (l : 10≤a.j) (h : a.Genuine) (p : a.tape.headD true=true) :
    FuseLine.First a.seed 0 (date a.ticks) ∧
    FuseLine.live (run a.seed (date a.ticks)) 0 :=
  report (a.gap l _ (a.state h)) ((a.contact _ (a.state h)).trans p)

theorem quiet (l : 10≤a.j) (h : a.Genuine) (p : a.tape.headD true=false) :
    ¬a.Heard := by
  rintro ⟨t,f⟩
  exact silent (a.gap l _ (a.state h)) ((a.contact _ (a.state h)).trans p) t f

theorem signal (l : 10≤a.j) (h : a.Genuine) :
    a.Heard ↔ a.tape.headD true=true := by
  constructor
  · intro e
    cases c : a.tape.headD true
    · exact False.elim (a.quiet l h c e)
    rfl
  intro e
  exact ⟨_,(a.arrival l h e).1.1⟩

theorem warning (l : 10≤a.j) (h : a.Genuine) (p : a.tape.length=10) :
    a.Heard ↔ a.tape=ten := by
  rw [a.signal l h]
  have v : a.tape.headD true=true ↔ a.tape.head?=some true := by
    generalize a.tape=w at p ⊢
    cases w with
    | nil => contradiction
    | cons b w => simp
  rw [v]
  exact (show _ ↔ a.tape.length=10 ∧ a.tape.head?=some true from
    ⟨fun e => ⟨p,e⟩,And.right⟩).trans (Beacon.unique a.P a.w a.j)

theorem ends (l : 10≤a.j) (h : a.Genuine) (p : a.tape.length=10)
    (f : Track.Approaches a.P a.w) (b : 0<a.P.length) :
    a.Heard ↔ Track.Ends (Track.boundary a.P a.w) (a.j+30) ∨
      Track.Ends (Track.boundary a.P a.w) (a.j+10) := by
  rw [a.warning l h p,←Beacon.two f b,Beacon.observed]
  exact ⟨fun e => ⟨(a.certified.mp h).1,e⟩,And.right⟩

end Trial
end Rule30.QueueVeto.FuseTrack
