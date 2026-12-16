import Rule30.TrackChimeAnswerSupport

namespace Rule30.TrackChime.Answer
open Rule30.DoubleRelay.Bobbin.Track hiding frame
open Rule30.DoubleRelay.Bobbin
open Rule30.HiddenTile.Ivy.Fifo (Word)
open Rule30.Quick.Seven.Library
open Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal
set_option Elab.async false
set_option maxHeartbeats 2000000
set_option exponentiation.threshold 1024
set_option maxRecDepth 6000
open Weave (Machine State)
open Rally (sel spread)
open FanIn (pop Spike)
open Steer.Duet (Send First read flight)
open Pulse137 (P M bank lead weight write valid Clear sig align R fits before after ender cap
  guard packed tailBits Terminal Lane Safe)

/-! Arbitrary pair streams have an exact, unscheduled
priority reply. With no active pair the station is quiet forever. -/

def query : Stream → Option Bool
  | [] => none
  | p::s => if active p then some (!(andBit p)) else query s
def sender (i : Nat) : Int := 196+548*↑i

variable {x : Row} {j : Int} {v : Stream} {z : Bool}

theorem At.locate (h : At x j v) (q : query v=some z) :
    ∃i<v.length,∃p : Pair,Input x (j+548*↑i) p ∧ active p=true ∧ (!(andBit p))=z := by
  induction v generalizing j with
  | nil => contradiction
  | cons p v ih =>
    rw [query] at q
    by_cases a : active p=true
    · rw [if_pos a] at q
      refine ⟨0,by simp,p,?_,a,Option.some.inj q⟩
      simpa using h.input
    rw [if_neg a] at q
    have e : p=(false,false) := by
      rcases p with ⟨u,v⟩
      cases u <;> cases v <;> first | rfl | contradiction
    rw [e] at h
    obtain ⟨i,l,u,f,b,c⟩ := ih h.skip q
    refine ⟨i+1,by rw [List.length_cons];omega,u,?_,b,c⟩
    rw [show j+548*↑(i+1:Nat)=j+548+548*↑i by omega]
    exact f

theorem At.silent (h : At x j v) (q : query v=none) (t : Nat) :
    read (run x t)=none := by
  induction v generalizing j with
  | nil => exact Steer.Duet.escape h.escape (by have := h.far;omega) t
  | cons p v ih =>
    rw [query] at q
    split at q
    · contradiction
    rename_i a
    have e : p=(false,false) := by
      rcases p with ⟨u,v⟩
      cases u <;> cases v <;> first | rfl | contradiction
    rw [e] at h
    exact ih h.skip q

theorem At.answer (h : At x j v) : (∃t,First x z t) ↔ query v=some z := by
  constructor
  · rintro ⟨t,e⟩
    cases q : query v with
    | none =>
      have a := e.1.symm.trans (h.silent q t)
      contradiction
    | some b =>
      obtain ⟨i,_,p,k,a,r⟩ := h.locate q
      rw [←r,(e.unique (k.report a)).1]
  intro q
  obtain ⟨i,_,p,k,a,r⟩ := h.locate q
  rw [←r]
  exact ⟨_,k.report a⟩

theorem diagnostic (r : Nat) (h : fits v.length r) (q : query v=some z) :
    ∃i<v.length,run (install v r) 7 (sender i)= !z ∧
      ∃t,First (Crank.set (run (install v r) 7) (sender i) z) (!z) t := by
  obtain ⟨i,l,p,w,a,c⟩ := (setup r h).locate q
  rw [←c,Bool.not_not]
  refine ⟨i,l,?_,eta p (28+548*↑i) (!(andBit p)),?_⟩
  · rw [show sender i=28+548*↑i+168 by unfold sender;omega]
    exact w.and
  rw [show sender i=28+548*↑i+168 by unfold sender;omega]
  exact w.reverse a

end Rule30.TrackChime.Answer
