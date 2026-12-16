import Rule30.TrackChimeFanInSpread

namespace Rule30.TrackChime.FanIn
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
open Rally (U bank S Room encode output sel train spread retries)

/-! The padding immediately after the physical plates has a
common size. The second set of blocks ends at a position shifted
by exactly three strides per activation. -/

def prefixZeros (B : Nat) (x : Word) := B-(output x).length
def gap (B R n : Nat) := B*(2*R-n-1)-1
def ending (B R : Nat) := B*(3*R)-3
def suffix (B R : Nat) (v x : Word) :=
  Z (prefixZeros B x) ++ repeated B v ++ Z (gap B R v.length) ++ [true] ++ Z (ending B R)
def pre (B : Nat) (x : Word) := output x ++ Z (prefixZeros B x)
def stem (B R : Nat) (v x : Word) := pre B x ++ stage B v ++ Z (gap B R v.length)
def raw (B R : Nat) (v x : Word) := output (x++suffix B R v x)
def target (R : Nat) (v : Word) := 2*R+3*pop v
def span (R : Nat) (v : Word) := 5*R+3*pop v

structure Fits (B R : Nat) (v x : Word) : Prop where
  large : 4≤B
  even : B%4=0
  front : (output x).length≤B
  room : 3*v.length<R

variable {B R : Nat} {v x : Word}

theorem expand (B R : Nat) (v x : Word) :
    raw B R v x=stem B R v x ++ bank ++ Z (ending B R) := by
  rw [raw,suffix,←List.append_assoc,←List.append_assoc,←List.append_assoc,←List.append_assoc,
    Rally.carry,Rally.carry,Rally.carry,Rally.carry,Rally.carry,Rally.blank,
    Rally.blank,Rally.blank]
  rfl

theorem pad_size (h : (output x).length≤B) : (pre B x).length=B := by
  rw [pre,List.length_append,Z_length,prefixZeros]
  omega

theorem pad_zero (h : (output x).length≤B) : Mask B (pre B x) := by
  intro i l e
  rw [pad_size h] at l
  rw [Nat.mod_eq_of_lt l] at e
  subst i;rfl

theorem Fits.stem_size (h : Fits B R v x) :
    (stem B R v x).length+1=B*target R v := by
  have u := h.room
  have n : 1≤2*R-v.length-1 := by omega
  have e : 1≤B*(2*R-v.length-1) := Nat.mul_pos (by have := h.large;omega) n
  rw [stem,List.length_append,List.length_append,pad_size h.front,stage_size,Z_length,gap,
    Nat.add_assoc (B+B*(v.length+3*pop v)),Nat.sub_add_cancel e,
    Nat.add_comm B (B*(v.length+3*pop v)),←Nat.mul_succ,←Nat.mul_add,target]
  congr 1;omega

theorem Fits.stem_zero (h : Fits B R v x) : Mask B (stem B R v x) := by
  rw [stem]
  have g := pad_zero h.front
  apply append _ (append _ g (by rw [pad_size h.front,Nat.mod_self]) (hidden B v h.even))
    _ (null _ _)
  rw [List.length_append,pad_size h.front,stage_size,Nat.add_mod,Nat.mod_self,
    Nat.mul_mod_right,Nat.zero_add,Nat.zero_mod]

theorem Fits.size (h : Fits B R v x) : (raw B R v x).length=B*span R v := by
  have t := h.stem_size
  have z : 3≤B*(3*R) := Nat.le_trans (by have := h.large;omega : 3≤B)
    (Nat.le_mul_of_pos_right _ (by have := h.room;omega))
  have e : span R v=target R v+3*R := by unfold span target;omega
  rw [expand,List.length_append,List.length_append,Z_length,ending,
    show bank.length=4 by rfl,e,Nat.mul_add]
  omega

theorem Fits.sentinel (h : Fits B R v x) :
    Spike (pick B 0 (raw B R v x)) (span R v) (target R v) := by
  have l := h.large
  have m := h.stem_size
  constructor
  · have p : 0<B := by omega
    have := pick_offset p p (raw B R v x)
    rw [h.size,Nat.mul_mod_right,Nat.sub_zero,Nat.zero_add,Nat.mod_self,
      Nat.add_zero,Nat.add_zero] at this
    exact Nat.eq_of_mul_eq_mul_left p this
  intro i u
  rw [pick_at_of_pos (by omega),Nat.add_zero,expand]
  by_cases t : i<target R v
  · have a := Nat.mul_le_mul_left B (show i+1≤target R v by omega)
    rw [Nat.mul_succ] at a
    rw [List.getElem?_append_left (by rw [List.length_append];omega),
      List.getElem?_append_left (by omega),h.stem_zero _ (by omega) (Nat.mul_mod_right ..),
      decide_eq_false (by omega : i≠target R v)]
  by_cases q : i=target R v
  · subst i
    rw [List.getElem?_append_left (by rw [List.length_append];change _<_+4;omega),
      List.getElem?_append_right (by omega),show B*target R v-(stem B R v x).length=1 by omega]
    simp [bank]
  have z := Nat.mul_le_mul_left B (show target R v+1≤i by omega)
  rw [Nat.mul_succ] at z
  have small := Nat.mul_lt_mul_of_pos_left u (show 0<B by omega)
  rw [←h.size,expand,List.length_append,List.length_append,Z_length,
    show bank.length=4 by rfl] at small
  rw [List.getElem?_append_right (by rw [List.length_append];change _+4≤_;omega),
    List.length_append,show bank.length=4 by rfl,Z,List.getElem?_replicate,
    if_pos (by omega),decide_eq_false q]

end Rule30.TrackChime.FanIn
