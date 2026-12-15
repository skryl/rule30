import Rule30.CompassBellPop

/-!
The extension count depends on the end address and the selected
appendant. A correction for the last surviving digit cancels the
old data bit, so only the distinction fresh / nonempty is needed.
-/

namespace Rule30.Rotor.Front.Pair.Compass.Bell
open Pulse (Word)
open Plan (Target)
open HeadPilot (q)

def rise (p : Target) (z k : Nat) (v : Word) := body p z k v-terminal z

def adjust (p : Target) (k : Nat) (v : Word) :=
  preview (odd k) (armed p k) v.head?

def count (p : Target) (z k : Nat) (v : Word) :=
  64*rise p z k v-adjust p k v

def gain (p : Target) (z k : Nat) (fresh : Bool) (v : Word) :=
  if fresh then unit k*rise p z k v else unit (k-1)*count p z k v

variable (p : Target) (z j : Nat) (b : Bool) (u v : Word)

theorem newWord :
    launch p z j []+unit j*rise p z j v=launch p z j v := by
  have h := (shape p z j v).1
  rw [launch,launch,body,rise,←Nat.mul_add]
  congr 1;omega

theorem stronger : adjust p j v≤64*rise p z j v := by
  cases v with
  | nil => simp [adjust,preview]
  | cons a w =>
    have h := (shape p z (j+1) w).1
    have f := small p j a w.head?
    rw [adjust,List.head?_cons,preview,rise,body,terminal]
    rw [terminal] at h
    have k : charge (odd j) (armed p j) a≤25 := by
      generalize odd j=o
      generalize armed p j=c
      cases o <;> cases c <;> cases a <;> decide
    omega

theorem revise :
    body p z j [b]+count p z (j+1) v=body p z j (b::v) := by
  have g := stronger p z (j+1) v
  have f := (shape p z (j+1) v).1
  have a := small p j b none
  have r := small p j b v.head?
  have s : cost p j b v.head?=cost p j b none+adjust p (j+1) v := by
    simp [cost,delta,adjust,reverse,preview]
  rw [count,rise,body,body,body,digit,digit,List.head?_nil]
  rw [rise] at g
  omega

theorem extension :
    launch p z j (u++[b])+unit (j+u.length)*count p z (j+u.length+1) v=
      launch p z j (u++b::v) := by
  induction u generalizing j with
  | nil =>
    rw [List.length_nil,Nat.add_zero,List.nil_append,List.nil_append,
      launch,launch,←Nat.mul_add,←revise p z j b v]
    congr 1;omega
  | cons a w ih =>
    have g := ih (j+1)
    have h := endpoint p z j a (w++[b])
    have e := endpoint p z j a (w++b::v)
    have same : skip p j a (w++b::v)=skip p j a (w++[b]) := by
      rw [skip,skip,Ring.suffixHead]
    rw [same] at e
    rw [List.cons_append,List.cons_append,List.length_cons,
      show j+(w.length+1)=j+1+w.length by omega]
    omega

theorem added :
    launch p z j u+gain p z (j+u.length) u.isEmpty v=launch p z j (u++v) := by
  by_cases h : u=[]
  · rw [h,List.length_nil,Nat.add_zero,List.isEmpty_nil,List.nil_append,gain,if_pos rfl]
    exact newWord ..
  obtain ⟨w,a,rfl⟩ := Ring.final u h
  rw [List.length_append,List.length_singleton,gain,if_neg (by simp),
    show j+(w.length+1)=j+w.length+1 by omega,Nat.add_sub_cancel,
    List.append_assoc,List.cons_append,List.nil_append]
  exact extension ..

theorem addedRow :
    q.after (row p z j u) (gain p z (j+u.length) u.isEmpty v)=
      row p z j (u++v) := by
  rw [row,Ring.advance,added,row]

end Rule30.Rotor.Front.Pair.Compass.Bell
