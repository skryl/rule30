import Rule30.DoubleRelayBobbinTrackQuietAnchorAxisStation

/-! The finite row distinguishes the entire paired label.
The geometric capacity lower bound is an actual input count. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Quiet.Anchor.Axis
open HiddenTile.Ivy.Fifo (Word line)
open TrackBeacon (clock)
open Four (relay source table)
open Rotor.Front.Pair.Compass.Queue.Station (armed start probe due neutral guarded)
open Watched.Control.Motion.Vault.Ray (Report)
set_option Elab.async false


private theorem numeral {x y : Word} (h : age 0 (Weave.input x)=age 0 (Weave.input y)) :
    x=y := by
  rw [age,age] at h
  have t : number (Weave.input x)=number (Weave.input y) := by omega
  clear h
  induction x generalizing y with
  | nil =>
    cases y with
    | nil => rfl
    | cons b y =>
      rw [head_byte] at t
      change 0=_ at t
      split at t <;> omega
  | cons a x ih =>
    rw [head_byte] at t
    cases y with
    | nil =>
      change _=0 at t
      split at t <;> omega
    | cons b y =>
      rw [head_byte] at t
      have e : a=b := by cases a <;> cases b <;> simp at t ⊢ <;> omega
      rw [e] at t ⊢
      rw [ih (y:=y) (by omega)]

private theorem coldBack {w v : Word} (g : cold w=cold v) : w=v := by
  induction w generalizing v with
  | nil => cases v <;> simp [cold,block] at g ⊢
  | cons b w ih =>
    cases v with
    | nil => simp [cold,block] at g
    | cons x v =>
      rw [cold,cold,List.flatMap_cons,List.flatMap_cons] at g
      have e : b=x ∧ cold w=cold v := by simpa [block,cold] using g
      rw [e.1,ih e.2]

private theorem back (b : Bool) {j : Nat} {w v : Word}
    (h : w.length=v.length) (g : data b j w=data b j v) : w=v := by
  induction j generalizing w v with
  | zero =>
    rw [data,data] at g
    exact coldBack (List.append_cancel_left g)
  | succ j ih =>
    cases w with
    | nil => cases v <;> simp_all
    | cons x w =>
      cases v with
      | nil => simp at h
      | cons y v =>
        rw [data,data] at g
        have e : x=y ∧ data b j w=data b j v := by simpa [block] using g
        rw [e.1,ih (by simpa using h) e.2]

variable {n : Nat} {w : Word} (l : w∈family n) (b : Bool)
local notation "K" => span n
local notation "T" => contact n
local notation "Z" => installed n w b
local notation "W" => input n w b
include l

theorem widthAt : (List.length W)=56*(n+1) := by
  rw [input,packet,Weave.length,size,label l]
  omega

theorem indexAt : Station.horizon source W 1=K := by
  rw [input,rank,label l]

theorem tape : line source W K=Weave.input (value b) := by
  rw [input,←label l]
  exact generated _ _ _

theorem elapsed : age 0 W+(hands source (56*(n+1)) (view n w b) K).elapsed=
    age K (Weave.input (value b)) := by
  rw [view,←widthAt l b,Station.same _ _ _ _ (by omega : K≤K+2),←tape l b]
  exact (aligned source W K).1

theorem recover {v : Word} (u : v∈family n) {c : Bool} (e : Z=installed n v c) :
    w=v ∧ b=c := by
  have t := sample l b
  rw [e,sample u c] at t
  subst c
  have q : view n w b=view n v b :=
    funext (fun i => congrFun e (i+Station.shiftBy K T))
  have y := elapsed l b
  rw [q] at y
  have h := elapsed u b
  have g : age 0 W=age 0 (input n v b) := Nat.add_right_cancel (y.trans h.symm)
  exact ⟨back b ((label l).trans (label u).symm) (numeral g),rfl⟩

end Rule30.DoubleRelay.Bobbin.Track.Quiet.Anchor.Axis
