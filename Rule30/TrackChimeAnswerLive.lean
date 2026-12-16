import Rule30.TrackChimeAnswerStop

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

/-! The logical criterion on arbitrary streams is an exact
comparison of the number of rising and falling pins. -/

open Pulse137 (seed seed_at forever back)

variable (v : Stream) (r : Nat) (h : fits v.length r)
include h

theorem selected (e : up v=down v) : pick (R r) 0 (tape v r)=Pulse137.seed := by
  have w := tape_size v r h
  have p : 0<R r := Nat.two_pow_pos _
  rw [amount,e,Nat.add_sub_cancel] at w
  have l : (pick (R r) 0 (tape v r)).length=547 :=
    (pick_length_of_dvd p p _ w (Nat.dvd_mul_left _ _)).trans (Nat.mul_div_cancel _ p)
  apply List.ext_getElem?
  intro i
  by_cases t : i<547
  · rw [pick_at_of_pos p,Nat.add_zero,seed_at _ t]
    cases i with
    | zero => rw [Nat.mul_zero];rfl
    | succ i =>
      have q : R r*(i+1)<amount v r := by
        rw [←tape_size v r h,w,Nat.mul_comm 547]
        exact Nat.mul_lt_mul_of_pos_left t p
      have z : (noise v r).length<R r*(i+1) := by
        rw [Nat.mul_succ]
        have := noise_size v r
        have := Pulse137.short v.length r
        unfold fits at h;omega
      rw [suffix _ _ h _ z q,target,e,Nat.add_sub_cancel,Nat.mul_comm 274]
      congr 1
      exact decide_eq_decide.mpr ⟨Nat.eq_of_mul_eq_mul_left p,fun a => by simp [a]⟩
  rw [List.getElem?_eq_none (by omega),List.getElem?_eq_none (by change 547≤i;omega)]

theorem inactive (e : up v=down v) : Safe (false,input v r) := by
  apply back (k:=2)
  · change 2<(input v r).length
    rw [input,List.length_append,block_size];omega
  rw [first]
  have w := tape_size v r h
  rw [amount,e,Nat.add_sub_cancel] at w
  apply back (k:=r)
  · change 2^(r-1)<(tape v r).length
    rw [w,R]
    have := Nat.pow_le_pow_right (by decide : 0<2) (show r-1≤r by omega)
    have := Nat.two_pow_pos r
    omega
  rw [M,(Latch.Silence.selected_at P _ r 547 (by rw [w,R,Nat.mul_comm])).1]
  exact (selected v r h e).symm ▸ forever

theorem terminal : Terminal (input v r) ↔ up v≠down v := by
  refine ⟨?_,dies v r h⟩
  rintro ⟨i,q⟩
  exact fun e => inactive v r h e i q

theorem emitter : Latch.Emitter P (input v r) (up v≠down v) := by
  apply Latch.Edge.of_unit _ (terminal v r h)
  intro e
  have a : 144≤(input v r).length := by rw [input,List.length_append,block_size];omega
  rw [e,List.length_nil] at a;omega



end Rule30.TrackChime.Answer
