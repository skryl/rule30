import Rule30.TrackChimeAnswerLayout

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

open Pulse137 (short size clear clear_append clear_zero)

/-! At the end of two sweeps all pulses in lane 0 modulo
137 are concentrated at the single trailing sentinel. -/

variable (v : Stream) (r : Nat)

theorem noise_size : (noise v r).length+137*down v=
    9864*v.length+2913+137*up v+138*sig v.length r := by
  rw [noise,List.length_append,Pulse137.written,align]
  have e := short v.length r
  have q : ∀i : Fin 3,Pulse137.weight (List.replicate i.val true)=138*i.val := by decide +kernel
  rw [q ⟨sig v.length r,by omega⟩]
  have := output_size v
  dsimp;omega

theorem stem_size (h : fits v.length r) : (stem v r).length+68=target v r := by
  rw [stem,List.length_cons,List.length_append,Z_length,before,target]
  have := noise_size v r
  have := short v.length r
  unfold fits at h
  omega

theorem tape_size (h : fits v.length r) : (tape v r).length=amount v r := by
  rw [tape,List.length_append,List.length_append,size,Z_length,after]
  have q := stem_size v r h
  unfold target at q
  unfold fits at h
  unfold amount
  omega

theorem aligned : Clear 0 (noise v r) := by
  apply clear_append (output_clear v)
  apply clear
  have q : ∀a b : Nat,a%137=36 → b≤2 → valid a (List.replicate b true)=true := by
    intro a b l t
    have u : a%137≠68 := by omega
    have v : (a+138)%137≠68 := by omega
    match b with
    | 0 => rfl
    | 1 => simp [List.replicate_succ,valid,u]
    | 2 => simp [List.replicate_succ,valid,u,v]
  unfold align
  apply q _ _ _ (short _ _)
  have := output_size v
  omega

theorem clean (i : Nat) (l : i<(stem v r).length) (e : i%137=0) :
    (stem v r)[i]?=some false := by
  cases i with
  | zero => rfl
  | succ i =>
    have u : Clear 0 (noise v r ++ Z (before v.length r)) :=
      clear_append (aligned v r) (clear_zero _ _)
    rw [stem,List.length_cons] at l
    rw [stem,List.getElem?_cons_succ]
    exact u _ (by omega) (by omega)

theorem suffix (h : fits v.length r) (i : Nat)
    (l : (noise v r).length<i) (u : i<amount v r) :
    (tape v r)[i]?=some (decide (i=target v r)) := by
  have e := stem_size v r h
  rw [tape]
  by_cases w : i<(stem v r).length
  · rw [List.getElem?_append_left (by rw [List.length_append];omega),List.getElem?_append_left w,
      decide_eq_false (by omega : i≠target v r)]
    rw [stem,List.length_cons,List.length_append,Z_length] at w
    rw [show i=i-1+1 by omega,stem,List.getElem?_cons_succ,List.getElem?_append_right
      (by omega),Z,List.getElem?_replicate,if_pos (by omega)]
  by_cases q : i<(stem v r).length+138
  · rw [List.getElem?_append_left (by rw [List.length_append,size];omega),
      List.getElem?_append_right (by omega)]
    have a : ∀k : Fin 138,bank[k.val]?=some (decide (k.val=68)) := by decide +kernel
    rw [a ⟨i-(stem v r).length,by omega⟩]
    congr 1
    exact decide_eq_decide.mpr (by dsimp;omega)
  have z := tape_size v r h
  rw [tape,List.length_append,List.length_append,Z_length,size] at z
  rw [List.getElem?_append_right (by rw [List.length_append,size];omega),
    List.length_append,size,Z,List.getElem?_replicate,if_pos (by omega),
    decide_eq_false (by omega : i≠target v r)]



end Rule30.TrackChime.Answer
