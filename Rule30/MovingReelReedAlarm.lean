import Rule30.MovingReelReedCode

/-!
An alarm is two marked highs 66 ticks apart at one fixed station.
It has no frame clock or input size parameter. Its exact possible
start dates are the surviving flagged frames.
-/
namespace Rule30.MovingReel.Reed
open DoubleRelay.Bobbin.Track (Alphabet)
open HiddenTile.Ivy.Fifo (Word)
open Spool (Frames block width)

def alarm (z : Row) := hit z ∧ hit (run z 66)
def twin (w : Word) (i : Nat) := w[i]?=some true ∧ w[i+1]?=some true

theorem twins (w : List Slot) (t : Nat) :
    alarm (run (board w) t) ↔ ∃i,twin (w.map result) i ∧ t=66*i+41 := by
  rw [alarm,←run_add,allTimes (ready w),allTimes (ready w)]
  constructor
  · rintro ⟨⟨i,h,q⟩,⟨j,g,u⟩⟩
    rw [show j=i+1 by omega] at g
    exact ⟨i,⟨h,g⟩,q⟩
  rintro ⟨i,⟨h,g⟩,q⟩
  exact ⟨⟨i,h,q⟩,⟨i+1,g,by omega⟩⟩

theorem gaps (w r : Word) (i : Nat) :
    twin (space w++r) i ↔ ∃k,i=2*w.length+k ∧ twin r k := by
  induction w generalizing i with
  | nil => simp [space]
  | cons x w ih =>
    rw [List.length_cons]
    match i with
    | 0 | 1 =>
      exact iff_of_false (by simp [space,twin]) (by rintro ⟨k,h,_⟩;omega)
    | i+2 =>
      change twin (space w++r) i ↔ _
      rw [ih]
      exact exists_congr (fun k=>and_congr_left (fun _=>by omega))

variable {α : Type} (a : Alphabet α) (flag : α → Bool)

theorem front (x : Option α) (r : Word) (i : Nat) :
    twin (frame a flag x++r) i ↔
      (i=0 ∧ tag flag x=true) ∨ ∃k,i=stride a+k ∧ twin r k := by
  have l : 3≤stride a := by unfold stride;omega
  match i with
  | 0 =>
    rw [or_iff_left (by rintro ⟨k,h,_⟩;omega)]
    simp [twin,frame]
  | 1 | 2 =>
    exact iff_of_false (by simp [frame,twin]) (by rintro (⟨h,_⟩|⟨k,h,_⟩) <;> omega)
  | i+3 =>
    change twin (space (block a x)++r) i ↔ _
    rw [gaps,Spool.size,or_iff_right (by omega)]
    exact exists_congr (fun k=>and_congr_left (fun _=>by unfold stride;omega))

theorem signals (w : Frames α) (i : Nat) :
    twin (stream a flag w) i ↔ ∃k,i=stride a*k ∧ tag flag w[k]?.join=true := by
  induction w generalizing i with
  | nil => simp [stream,twin,tag]
  | cons x w ih =>
    rw [stream,List.flatMap_cons,←stream,front]
    constructor
    · rintro (⟨h,e⟩|⟨j,h,d⟩)
      · exact ⟨0,by omega,e⟩
      obtain ⟨k,q,f⟩ := (ih j).mp d
      exact ⟨k+1,by rw [Nat.mul_succ];omega,f⟩
    rintro ⟨k,h,e⟩
    cases k with
    | zero => exact .inl ⟨by omega,e⟩
    | succ k =>
      rw [Nat.mul_succ] at h
      exact .inr ⟨_,by rw [h,Nat.add_comm],(ih _).mpr ⟨k,rfl,e⟩⟩

def row (w : Frames α) := board (pairs a flag false w)

theorem exactTimes (w : Frames α) (t : Nat) :
    alarm (run (row a flag w) t) ↔
      ∃k,t=66*(stride a*k)+41 ∧ tag flag (mask false w)[k]?.join=true := by
  rw [row,twins,projected]
  constructor
  · rintro ⟨i,h,e⟩
    obtain ⟨k,rfl,d⟩ := (signals a flag _ i).mp h
    exact ⟨k,e,d⟩
  rintro ⟨k,e,d⟩
  exact ⟨_,(signals a flag _ _).mpr ⟨k,rfl,d⟩,e⟩

theorem occurs (w : Frames α) :
    (∃t,alarm (run (row a flag w) t)) ↔ ∃x∈Spool.select false w,flag x=true := by
  rw [←clean]
  constructor
  · rintro ⟨t,h⟩
    obtain ⟨k,_,e⟩ := (exactTimes a flag w t).mp h
    cases u : (mask false w)[k]? with
    | none => simp [u,tag] at e
    | some x =>
      cases x with
      | none => simp [u,tag] at e
      | some x =>
        rw [u] at e
        exact ⟨x,List.mem_filterMap.mpr ⟨_,List.mem_of_getElem? u,rfl⟩,e⟩
  rintro ⟨x,l,h⟩
  obtain ⟨s,m,e⟩ := List.mem_filterMap.mp l
  change s=some x at e
  subst s
  obtain ⟨k,d⟩ := List.mem_iff_getElem?.mp m
  exact ⟨_,(exactTimes a flag w _).mpr ⟨k,rfl,by rw [d];exact h⟩⟩

end Rule30.MovingReel.Reed
