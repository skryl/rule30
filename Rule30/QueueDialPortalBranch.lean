import Rule30.QueueDialPortalCost
import Rule30.DoubleRelayBobbinWeaveTap

/-! A positive raw head at a selected slot is the complement of a generated continuation marker. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Portal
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
open ForwardLoom.B67.Parity (pair leaves tile stride)
local notation "vote" => ForwardLoom.Bobbin.Dispatch.parity
local notation "pulse" => ForwardLoom.B67.Parity.Pulse
local notation "fits" => ForwardLoom.B67.Parity.Fits
local notation "encode" => ForwardLoom.B67.Parity.code
local notation "zeros" => Track.Z


variable {P v w : Word} {m j h i : Nat}

theorem position {u : Word} {r : Nat} {b : Bool} (a : u[r]?=some b) :
    ∃x y,u=x++b::y ∧ x.length=r := by
  induction u generalizing r with
  | nil => simp at a
  | cons c u ih =>
    cases r with
    | zero => exact ⟨[],u,by simp at a;rw [a];rfl,rfl⟩
    | succ r =>
      rw [List.getElem?_cons_succ] at a
      obtain ⟨x,y,z,e⟩ := ih a
      exact ⟨c::x,y,by rw [z];rfl,by rw [List.length_cons,e]⟩

theorem mark (p : pulse P m j) (g : fits m h w.length) (a : v[i]?=some true) :
    (generated P m h j w v)[stride h*i+stride h/2]?=some (!vote w) := by
  obtain ⟨l,_⟩ := List.getElem?_eq_some_iff.mp a
  rw [action p g _ _ l,ForwardLoom.B67.Parity.choose]
  cases vote w
  · exact a
  exact List.getElem?_replicate_of_lt l

theorem reads (p : pulse P m j) (g : fits m h w.length) (z : w.length%2=0) (a : v[i]?=some true) :
    (atRank P (gated m h j w v) (rank P m h j w.length v i)).tape.head?=some (vote w) := by
  obtain ⟨x,y,b,d⟩ := position (mark p g a)
  have e : ((machine P).state (false,gated m h j w v) 2).2=x++(!vote w)::y := by
    rw [gated,flow P m _ p.len _ _ z]
    exact b
  have u := (Weave.QueueRun.input_visit e).1
  obtain ⟨r,_,t⟩ := u.1
  obtain ⟨s,c,_⟩ := (u.2 r t).2
  rw [rank,←atTwo p,←d]
  change (tapeAt (Weave.QueueRun.source (machine P)) (input (gated m h j w v))
    (Weave.QueueRun.time (machine P) (gated m h j w v) 2+8*x.length)).head?=_
  rw [c,List.head?_cons,Bool.not_not]

end Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Portal
