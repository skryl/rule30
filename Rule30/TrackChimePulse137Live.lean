import Rule30.TrackChimePulse137Stop

namespace Rule30.TrackChime.Pulse137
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

/-! All inactive pins produce the same fixed point in phase
one, with a single high at index 137 in a 274-digit word. -/

def Safe (s : State) := ∀i,(M.state s i).2.length≠1
def seed : Word := Z 274 ++ true::Z 272
def fixed : Word := Z 137 ++ true::Z 136

theorem back {s : State} {k : Nat}
    (l : 2^(k-1)<s.2.length) (f : Safe (M.state s k)) : Safe s := by
  intro i h
  by_cases a : i<k
  · have v := Latch.wide P s i
    change s.2.length≤2^i*(M.state s i).2.length at v
    rw [h,Nat.mul_one] at v
    have := Nat.pow_le_pow_right (by decide : 0<2) (show i≤k-1 by omega)
    omega
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt a)
  rw [Machine.advance] at h
  exact f j h

theorem stays (i : Nat) : M.state (true,fixed) i=(true,fixed) := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [Machine.state,ih]
    decide +kernel

theorem forever : Safe (false,seed) := by
  apply back (k:=1) (by decide +kernel)
  rw [show M.state (false,seed) 1=(true,fixed) by decide +kernel]
  intro i
  rw [stays]
  decide +kernel

theorem seed_at (i : Nat) (l : i<547) : seed[i]?=some (decide (i=274)) := by
  rw [seed]
  by_cases u : i<274
  · rw [List.getElem?_append_left (by rw [Z_length];omega),Z,List.getElem?_replicate,
      if_pos u,decide_eq_false (by omega : i≠274)]
  rw [List.getElem?_append_right (by rw [Z_length];omega),Z_length]
  by_cases e : i=274
  · rw [e];rfl
  rw [show i-274=i-275+1 by omega,List.getElem?_cons_succ,Z,List.getElem?_replicate,
    if_pos (by omega),decide_eq_false e]

variable (v : Word) (r : Nat) (h : fits v.length r)
include h

theorem selected (e : pop v=0) : pick (R r) 0 (tape v r)=seed := by
  have w := tape_size v r h
  have p : 0<R r := Nat.two_pow_pos _
  rw [amount,e,Nat.mul_zero,Nat.add_zero] at w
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
        rw [noise_size,e,Nat.mul_succ]
        have := short v.length r
        unfold fits at h;omega
      rw [suffix _ _ h _ z q,target,e,Nat.mul_zero,Nat.add_zero,Nat.mul_comm 274]
      congr 1
      exact decide_eq_decide.mpr ⟨Nat.eq_of_mul_eq_mul_left p,fun a => by simp [a]⟩
  rw [List.getElem?_eq_none (by omega),List.getElem?_eq_none (by change 547≤i;omega)]

theorem inactive (e : pop v=0) : Safe (false,input v r) := by
  apply back (k:=2)
  · change 2<(input v r).length
    rw [input,List.length_append,block_size];omega
  rw [first]
  have w := tape_size v r h
  rw [amount,e,Nat.mul_zero,Nat.add_zero] at w
  apply back (k:=r)
  · change 2^(r-1)<(tape v r).length
    rw [w,R]
    have := Nat.pow_le_pow_right (by decide : 0<2) (show r-1≤r by omega)
    have := Nat.two_pow_pos r
    omega
  rw [M,(Latch.Silence.selected_at P _ r 547 (by rw [w,R,Nat.mul_comm])).1]
  exact (selected v r h e).symm ▸ forever

theorem terminal : Terminal (input v r) ↔ 0<pop v := by
  refine ⟨?_,active v r h⟩
  rintro ⟨i,q⟩
  exact Nat.pos_of_ne_zero (fun e => inactive v r h e i q)

theorem source : Latch.Emitter P (input v r) (0<pop v) := by
  apply Latch.Edge.of_unit _ (terminal v r h)
  intro e
  have a : 144≤(input v r).length := by rw [input,List.length_append,block_size];omega
  rw [e,List.length_nil] at a;omega

end Rule30.TrackChime.Pulse137
