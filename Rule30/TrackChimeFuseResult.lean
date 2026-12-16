import Rule30.TrackChimeFuseLayout

namespace Rule30.TrackChime.Fuse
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

/-! A common projection yields a single sentinel. All
nonempty subsets of contacts shift it into the eventual erase lane. -/

def core (v : Word) (r : Nat) := pick 16 0 (tape v r)
variable (v : Word) (r : Nat)

theorem compact (h : fits v.length r) :
    (Latch.machine P).state (false,input v r) 6=(false,core v r) := by
  rw [show 6=2+4 from rfl,Machine.advance,first]
  exact (Latch.Silence.selected_at P _ 4 (amount v r) (tape_size v r h)).1

theorem spike (h : fits v.length r) :
    Spike (core v r) (amount v r) (target v r) := by
  have e := tape_size v r h
  have s := stem_size v r h
  constructor
  · rw [core,pick_length,e];omega
  intro i u
  rw [core,pick_at_of_pos (by decide),Nat.add_zero,tape]
  by_cases t : 16*i<(stem v r).length
  · rw [List.getElem?_append_left (by rw [List.length_append];omega),
      List.getElem?_append_left t,hidden _ _ _ t,decide_eq_false (by omega : i≠target v r)]
  by_cases q : 16*i<(stem v r).length+34
  · rw [List.getElem?_append_left (by rw [List.length_append,size];omega),
      List.getElem?_append_right (by omega)]
    by_cases g : i=target v r
    · rw [show 16*i-(stem v r).length=31 by omega,decide_eq_true g]
      rfl
    rw [show 16*i-(stem v r).length=15 by omega,decide_eq_false g]
    rfl
  rw [tape,List.length_append,List.length_append,size,Z_length] at e
  rw [List.getElem?_append_right (by rw [List.length_append,size];omega),
    List.length_append,size,Z,List.getElem?_replicate,if_pos (by omega),
    decide_eq_false (by omega : i≠target v r)]

theorem inactive (h : fits v.length r) (e : pop v=0) : Safe (false,input v r) := by
  have t := spike v r h
  rw [target,amount,e,Nat.mul_zero,Nat.sub_zero,Nat.sub_zero] at t
  apply back (k:=6)
  · change 32<(input v r).length
    rw [input,List.length_append,block_size];omega
  rw [compact _ _ h]
  exact live _ r t

theorem active (h : fits v.length r) (e : 0<pop v) : Terminal (input v r) := by
  obtain ⟨j,u⟩ := stop (core v r) r (33*pop v) (spike v r h) (by omega) (bound v r h)
  refine ⟨6+j,?_⟩
  rw [Machine.advance,compact _ _ h]
  exact u

theorem terminal (h : fits v.length r) : Terminal (input v r) ↔ 0<pop v := by
  refine ⟨?_,active v r h⟩
  rintro ⟨i,q⟩
  exact Nat.pos_of_ne_zero (fun e => inactive v r h e i q)

theorem source (h : fits v.length r) :
    Latch.Emitter P (input v r) (0<pop v) := by
  apply Latch.Edge.of_unit _ (terminal v r h)
  intro e
  have a : 92≤(input v r).length := by rw [input,List.length_append,block_size];omega
  rw [e,List.length_nil] at a;omega

end Rule30.TrackChime.Fuse
