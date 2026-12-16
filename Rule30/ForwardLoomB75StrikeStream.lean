import Rule30.ForwardLoomB75StrikeWait

namespace Rule30.ForwardLoom.B75.Strike
open Rule30.HiddenTile
open Rule30.HiddenTile.Holly
open Rule30.HiddenTile.Holly.Home.Nine
open Rule30.Recurrent (frame)
open Rule30.HiddenTile.Fir (view)
open Rule30.Routing.Op (LeftEq)
set_option Elab.async false

open Meter (slot good distance Schedule)

def date (D : Nat → Nat) (k : Nat) := 19+D k
def arrival (D : Nat → Nat) (t : Nat) := (List.range (t+1)).any fun i => date D i == t
def drive (x : Row) (D : Nat → Nat) : Nat → Row
  | 0 => x
  | t+1 =>
    let y := drive x D t
    Rule30.step (if arrival D t then pin y true else y)
def prior (D : Nat → Nat) : Nat → Nat
  | 0 => D 0
  | k+1 => distance D k

variable {x : Row} {D : Nat → Nat} {k t : Nat}

theorem ordered (h : Schedule D) {i j : Nat} (l : i≤j) : date D i≤date D j := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le l
  induction j with
  | zero => exact Nat.le_refl _
  | succ j ih =>
    have := h.later (i+j)
    rw [←Nat.add_assoc]
    unfold date at *
    omega

theorem floorDate (h : Schedule D) (i : Nat) : i≤date D i := by
  induction i with
  | zero => omega
  | succ i ih =>
    have := h.later i
    unfold date at *
    omega

theorem actual (h : Schedule D) (k : Nat) : arrival D (date D k)=true := by
  simp only [arrival,List.any_eq_true,List.mem_range,beq_iff_eq]
  exact ⟨k,by have := floorDate h k;omega,rfl⟩

theorem skipped (h : Schedule D) (a : date D k<t) (b : t<date D (k+1)) :
    arrival D t=false := by
  rw [Bool.eq_false_iff]
  intro a
  simp only [arrival,List.any_eq_true,List.mem_range,beq_iff_eq] at a
  obtain ⟨i,_,e⟩ := a
  rcases Nat.lt_or_ge k i with l|l
  · have : date D (k+1)≤date D i := ordered h (Nat.succ_le_of_lt l)
    omega
  have := ordered h l
  omega

theorem preface (h : Schedule D) (x : Row) (l : t≤date D 0) :
    drive x D t=run x t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    have a : arrival D t=false := by
      rw [Bool.eq_false_iff]
      intro a
      simp only [arrival,List.any_eq_true,List.mem_range,beq_iff_eq] at a
      obtain ⟨i,_,e⟩ := a
      have := ordered h (Nat.zero_le i)
      omega
    rw [drive,a,ih (by omega),run]
    rfl

theorem plus (h : Schedule D) (k : Nat) :
    date D k+distance D k=date D (k+1) := by
  have := h.later k
  unfold date Meter.distance;omega

theorem between (h : Schedule D) (x : Row) (k t : Nat)
    (l : 0<t) (u : t≤distance D k) :
    drive x D (date D k+t)=run (pin (drive x D (date D k)) true) t := by
  induction t with
  | zero => contradiction
  | succ t ih =>
    rw [←Nat.add_assoc,drive,run]
    by_cases p : t=0
    · rw [p,Nat.add_zero,actual h,run];rfl
    have := plus h k
    rw [skipped h (k:=k) (by omega) (by omega),ih (by omega) (by omega)]
    rfl

theorem armed (h : Schedule D) (g : Base x 0) (k : Nat) :
    Ready (drive x D (date D k)) (slot (prior D k/524288)) := by
  induction k with
  | zero =>
    rw [preface h x (Nat.le_refl _),date,run_add,prior]
    obtain ⟨n,e⟩ := h.aligned 0
    rw [e,Nat.mul_div_cancel_left _ (by decide : 0<524288)]
    exact Ready.wait g.contact n
  | succ k ih =>
    have a := h.spacing k
    rw [←plus h,between h x k _ a.1 (Nat.le_refl _),prior]
    exact ih.reset _ a.1 a.2

theorem isPin (h : Schedule D) (g : Base x 0) (k : Nat) :
    let z := drive x D (date D k)
    z (-8)=false ∧ pin z true (-8)=true ∧ ∀j : Int,j≠ -8 → pin z true j=z j :=
  ⟨Contact.native (armed h g k),rfl,fun _ e => if_neg e⟩

theorem compared (h : Schedule D) (g : Base x 0) (k t : Nat)
    (u : t≤distance D k) :
    alarm.fires (drive x D (date D k+t)) ↔ t=959 ∧ good (prior D k) := by
  have a := armed h g k
  by_cases z : t=0
  · rw [z,Nat.add_zero]
    exact iff_of_false (a.silent 0) (by omega)
  rw [between h x _ _ (by omega) u]
  apply a.read
  cases k with
  | zero => exact h.aligned 0
  | succ k => exact (h.spacing k).2

end Rule30.ForwardLoom.B75.Strike
