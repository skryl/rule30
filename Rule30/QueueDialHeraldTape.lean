import Rule30.QueueDialHeraldSuffix

/-! An arbitrary suffix of the generated tape remains readable from the actual configuration after processing its prefix. -/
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

theorem recover (u v : Word) (h : input u=input v) : u=v := by
  induction u generalizing v with
  | nil =>
    have d := congrArg List.length h
    rw [Weave.length,Weave.length,List.length_nil] at d
    exact (List.eq_nil_of_length_eq_zero (by omega)).symm
  | cons b u ih =>
    cases v with
    | nil =>
      have d := congrArg List.length h
      rw [Weave.length,Weave.length,List.length_nil,List.length_cons] at d
      omega
    | cons c v =>
      rw [Weave.input,Weave.input,List.flatMap_cons,List.flatMap_cons] at h
      obtain ⟨f,l⟩ := List.append_inj h (by cases b <;> cases c <;> rfl)
      have e : b=c := by cases b <;> cases c <;> simp_all [Weave.letter]
      subst c
      exact congrArg (List.cons b) (ih _ l)

theorem pass {P w v : Word} {t i : Nat} (a : i≤v.length)
    (e : (atRank P w t).tape=input v) :
    ∃y,(atRank P w (t+8*i)).tape=input (v.drop i)++y := by
  have u : input v=input (v.take i)++input (v.drop i) := by
    rw [Weave.input,Weave.input,Weave.input,←List.flatMap_append,List.take_append_drop]
  have b : (input (v.take i)).length=8*i := by rw [Weave.length,List.length_take_of_le a]
  rw [atRank,Code.plus,←atRank,←b]
  generalize atRank P w t=c at *
  cases c with
  | mk q s =>
    change s=_ at e
    rw [e,u,Code.passBy]
    exact ⟨_,rfl⟩

variable {P v w : Word} {m j h i : Nat}

theorem residual (p : pulse P m j) (g : fits m h w.length) (z : w.length%2=0)
    (a : i<v.length) :
    ∃y,(Portal.test P m h j w v i).tape=
      input ((generated P m h j w v).drop (stride h*i+stride h/2))++y := by
  have t : stride h*i+stride h/2 ≤ (generated P m h j w v).length := by
    rw [divided,List.length_append]
    have := ahead p g a
    omega
  refine pass t ?_
  have r := Weave.QueueRun.tape (machine P) (gated m h j w v) 2
  rw [Weave.QueueRun.time,Portal.atTwo p,gated,Portal.flow P m _ p.len _ _ z] at r
  exact r

theorem distinct (p : pulse P m j) {x y : Word} (u : Word) (e : x.length=y.length)
    (g : fits m h (labels u x).length) (z : (labels u x).length%2=0) (a : i<v.length)
    (d : (Portal.test P m h j (labels u x) v i).tape=
      (Portal.test P m h j (labels u y) v i).tape) : x=y := by
  have l : (labels u x).length=(labels u y).length := by rw [width,width,e]
  have f : fits m h (labels u y).length := l ▸ g
  have b : (labels u y).length%2=0 := l ▸ z
  obtain ⟨_,r⟩ := residual p g z a
  obtain ⟨_,t⟩ := residual p f b a
  rw [r,t] at d
  apply behind p u e g a
  apply recover
  exact List.append_inj_left d (by
    rw [Weave.length,Weave.length,List.length_drop,List.length_drop,
      Portal.dimension p g z,Portal.dimension p f b])

end Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Herald
