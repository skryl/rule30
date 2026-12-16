import Rule30.TrackChimeFanInParity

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

/-! A second disjoint block belongs to each contact. It
contains only copies of that contact's bit. The first two sweeps
turn the copies into length, invisible at the next sampling stride. -/

def pop : Word → Nat
  | [] => 0
  | t::v => t.toNat+pop v

def repeated (B : Nat) (v : Word) := v.flatMap (List.replicate B)
def stage (B : Nat) (v : Word) := encode (repeated B v)
def Mask (B : Nat) (w : Word) :=
  ∀i<w.length, i%B=0 → w[i]?=some false

variable (B : Nat) (v : Word)

theorem population : pop v≤v.length := by
  induction v with
  | nil => exact Nat.le_refl _
  | cons t v ih =>
    rw [pop,List.length_cons]
    cases t <;> simp [Bool.toNat] <;> omega

theorem any : Rally.signal (retries v)=true ↔ 0<3*pop v := by
  induction v with
  | nil => decide
  | cons t v ih =>
    rw [retries,List.map_cons,←retries,Rally.signal,pop]
    cases t
    · simpa [Rally.armed] using ih
    simp [Rally.armed];omega

theorem repeated_size : (repeated B v).length=B*v.length := by
  induction v with
  | nil => simp [repeated]
  | cons t v ih =>
    rw [repeated,List.flatMap_cons,←repeated,List.length_append,List.length_replicate,
      ih,List.length_cons,Nat.mul_succ];omega

theorem head (t : Bool) :
    stage B (t::v)=(if t then train B else Z B) ++ stage B v := by
  rw [stage,repeated,List.flatMap_cons,Rally.split]
  cases t
  · rw [if_neg (by decide),←show Z B=List.replicate B false from rfl,Rally.blank]
    rfl
  rfl

theorem stage_size : (stage B v).length=B*(v.length+3*pop v) := by
  induction v with
  | nil => simp [stage,repeated,Rally.encode,pop]
  | cons t v ih =>
    rw [head,List.length_append,ih,List.length_cons,pop]
    cases t
    · rw [if_neg (by decide),Z_length,Bool.toNat_false,
        show v.length+1+3*(0+pop v)=v.length+3*pop v+1 by omega,Nat.mul_succ]
      omega
    rw [if_pos rfl,Rally.train_size,Bool.toNat_true,
        show v.length+1+3*(1+pop v)=v.length+3*pop v+4 by omega,
        Nat.mul_add B (v.length+3*pop v)]
    omega

theorem append {x y : Word} (h : Mask B x) (l : x.length%B=0) (f : Mask B y) :
    Mask B (x++y) := by
  intro i w e
  by_cases a : i<x.length
  · rw [List.getElem?_append_left a];exact h _ a e
  rw [List.getElem?_append_right (Nat.le_of_not_lt a)]
  rw [List.length_append] at w
  apply f _ (by omega)
  rw [←Nat.dvd_iff_mod_eq_zero]
  exact Nat.dvd_sub (Nat.dvd_of_mod_eq_zero e) (Nat.dvd_of_mod_eq_zero l)

theorem null (n : Nat) : Mask B (Z n) := by
  intro i l _
  rw [Z_length] at l
  rw [Z,List.getElem?_replicate,if_pos l]

theorem train_zero (n : Nat) (u : B%4=0) : Mask B (train n) := by
  have g : pick 4 0 (train n)=Z n := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [Rally.train_step,pick_append (by decide) (by decide),
        show (0+4-bank.length%4)%4=0 by rfl,ih,Z,Z,List.replicate_succ]
      rfl
  intro i l e
  have w : i%4=0 :=
    Nat.mod_eq_zero_of_dvd (Nat.dvd_trans (Nat.dvd_of_mod_eq_zero u) (Nat.dvd_of_mod_eq_zero e))
  have v := pick_at_of_pos (M:=4) (by decide) 0 (train n) (i/4)
  rw [Rally.train_size] at l
  rw [g,Z,List.getElem?_replicate,if_pos (by omega),show 4*(i/4)+0=i by omega] at v
  exact v.symm

theorem hidden (u : B%4=0) : Mask B (stage B v) := by
  induction v with
  | nil => exact null B 0
  | cons t v ih =>
    rw [head]
    apply append _ _ _ ih
    · split
      · exact train_zero _ _ u
      exact null _ _
    split
    · rw [Rally.train_size,Nat.mul_mod_left]
    rw [Z_length,Nat.mod_self]

end Rule30.TrackChime.FanIn
