import Rule30.DoubleRelayBobbinTrackQuietAnchorSquareStation

/-! The receiver retains the source counter history. Since
the initial age is smaller than the final rank modulus,
that history distinguishes every full input vector. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Quiet.Anchor.Square
open HiddenTile.Ivy.Fifo (Word line)
open TrackBeacon (clock)
open Four (relay source table)
open Rotor.Front.Pair.Compass.Queue.Station (armed start probe due neutral guarded)
open Watched.Control.Motion.Vault.Ray (Report)
set_option Elab.async false


private theorem early {a b k e u v : Nat} (h : a+e=k*u) (z : b+e=k*v)
    (l : a<k) (r : b<k) : a=b := by
  rcases Nat.lt_trichotomy u v with t|t|t
  · have m := Nat.mul_le_mul_left k t
    rw [Nat.mul_succ] at m
    omega
  · rw [t] at h
    omega
  have m := Nat.mul_le_mul_left k t
  rw [Nat.mul_succ] at m
  omega

private theorem restore {u v : Word} (h : Axis.initial (neutral u)=Axis.initial (neutral v)) :
    u=v := by
  induction u generalizing v with
  | nil =>
    cases v with
    | nil => rfl
    | cons b v =>
      change Axis.initial []=Axis.initial (block ⟨b,none⟩ ++ neutral v) at h
      cases b <;> simp [Axis.initial,age,block,head_byte] at h <;>
        change 2*0=_ at h <;> omega
  | cons x u ih =>
    cases v with
    | nil =>
      change Axis.initial (block ⟨x,none⟩ ++ neutral u)=Axis.initial [] at h
      cases x <;> simp [Axis.initial,age,block,head_byte] at h <;>
        change _=2*0 at h <;> omega
    | cons b v =>
      change Axis.initial (block ⟨x,none⟩ ++ neutral u)=
        Axis.initial (block ⟨b,none⟩ ++ neutral v) at h
      have e : x=b ∧ Axis.initial (neutral u)=Axis.initial (neutral v) := by
        cases x <;> cases b <;> simp [Axis.initial,age,block,head_byte] at * <;> omega
      rw [e.1,ih e.2]

private theorem apart {u v : Word} {x y : Bool} {j : Nat} (l : u.length=v.length)
    (h : Axis.put x j u=Axis.put y j v) : x=y ∧ u=v := by
  induction j generalizing u v with
  | zero => exact List.cons.inj h
  | succ j ih =>
    cases u with
    | nil => cases v <;> simp [Axis.put] at * <;> exact h
    | cons a u =>
      cases v with
      | nil => simp at l
      | cons b v =>
        rw [Axis.put,Axis.put,List.cons.injEq] at h
        rw [List.length_cons,List.length_cons] at l
        obtain ⟨p,q⟩ := ih (Nat.succ.inj l) h.2
        rw [h.1,q,p]
        exact ⟨rfl,rfl⟩

private theorem addOne (w : Word) (b : Bool) (j : Nat) :
    (Axis.put b j w).length=w.length+1 := by
  induction j generalizing w with
  | zero => rfl
  | succ j ih => cases w <;> simp [Axis.put,ih]

variable {n : Nat} {w : Word} (l : w∈family n) (x y : Bool)
local notation "K" => span n
local notation "T" => contact n
local notation "W" => input n w x y
local notation "Z" => installed n w x y
local notation "D" => codeBit n x y
include l

theorem widthAt : (List.length W)=56*(n+2) := by
  rw [input,packet,Weave.length,size,label l]
  omega

theorem indexAt : Station.horizon source W 1=K := by
  rw [input,rank,label l]

theorem tape : line source W K=Weave.input (copies (weight (which n) x y)) := by
  rw [input,←label l]
  exact generated _ _ _ _

theorem elapsed : age 0 W+(hands source (56*(n+2)) (view n w x y) K).elapsed=
    2^K*(3+2*number (line source W K)) := by
  rw [view,←widthAt l x y,Station.same _ _ _ _ (by omega : K≤K+2)]
  exact (aligned source W K).1

theorem short : age 0 W<2^K := by
  have e : (List.length W)+2≤K := by rw [widthAt l x y,span];omega
  have t := Nat.pow_le_pow_right (by decide : 0<2) e
  have h := Station.bound W
  rw [Nat.pow_add] at t
  rw [age,Nat.pow_zero,Nat.one_mul]
  omega

theorem recover {v : Word} (u : v∈family n) {b c : Bool} (e : Z=installed n v b c) :
    w=v ∧ x=b ∧ y=c := by
  have q : view n w x y=view n v b c :=
    funext (fun i => congrFun e (i+Station.shiftBy K T))
  have z := elapsed l x y
  rw [q] at z
  have g := early z (elapsed u b c) (short l x y) (short u b c)
  rw [input,input,displaced,displaced,label l,label u] at g
  have eq := restore (Nat.add_right_cancel g)
  have ll : w.length=v.length := (label l).trans (label u).symm
  have l1 : (Axis.put y (which n).k w).length=(Axis.put c (which n).k v).length := by
    rw [addOne,addOne,ll]
  obtain ⟨d,s⟩ := apart l1 eq
  obtain ⟨r,t⟩ := apart ll s
  exact ⟨t,d,r⟩

end Rule30.DoubleRelay.Bobbin.Track.Quiet.Anchor.Square
