import Rule30.LampStopBorrowToggleWriteScript
import Rule30.LampStopBorrowToggleBoundary

/-!
Every finite script, including any number of resets and READs,
uses the same alternating left and blank right exteriors. The
detector cannot fire after the final command or in its handoff.
-/
namespace Rule30.LampStop.Borrow.Toggle.Write.Finite
open HiddenTile.Restart (Past)
open Closed (strip rest)
set_option Elab.async false
set_option maxHeartbeats 2000000

def script (v : List Op) : Script := fun n => v[n]?.getD (.change idle)
def source (v : List Op) := compile (script v)
def install (v : List Op) (s : Bool) :=
  face (initial s) (strip (deck (source v)) 0 (12*v.length))

variable {x : Row} {v : List Op} {s : Bool} {n t : Nat} {i : Int}

theorem frontiers (v : List Op) (s : Bool) :
    Past (install v s) (-23-1152*↑v.length) ∧
    (∀i,0<i → install v s i=false) ∧
    ∀i,i< -23 → install v s i=install v (!s) i := by
  refine ⟨?_,?_,?_⟩
  · intro i l
    rw [install,face,if_pos (by omega)]
    exact Closed.fixed (deck (source v)) 0 (12*v.length) _ (by omega)
  · intro i l
    rw [install,face,if_neg (by omega),if_neg (by omega)]
  intro i l
  rw [install,install,face,face,if_pos l,if_pos l]

theorem reaches (h : Fits x (install v s)) (n : Nat) (l : n≤12*v.length) :
    Fits (run x (24*n))
      (face (record (source v) s n) (strip (deck (source v)) n (12*v.length-n))) := by
  induction n with
  | zero => exact h
  | succ n ih =>
    rw [Nat.mul_succ,run_add]
    have z := ih (by omega)
    rw [show 12*v.length-n=12*v.length-(n+1)+1 by omega] at z
    apply step (w:=record (source v) s n) _ (legal _ _ _)
    intro i u
    rw [z _ u,face]
    split
    · rename_i q
      rw [strip,prepare]
      exact aligned (source v) s n _ _
        (face_sites _ (strip (deck (source v)) (n+1) (12*v.length-(n+1))))
        (face_sites _ (strip (deck (source v)) (n+1) (12*v.length-(n+1))))
        (fun j g => by rw [face,face,if_pos g,if_pos g]) i q
    · rename_i q
      rw [plant,if_neg q]

theorem silent (h : Fits x (install v s)) (l : 288*v.length≤t) :
    ¬Probe.detector.fires (run x t) := by
  have p : Past (run x (288*v.length)) (-23) := by
    intro i u
    rw [show 288*v.length=24*(12*v.length) by omega,reaches h _ (Nat.le_refl _) _ (by omega),
      face,if_pos u,Nat.sub_self,strip,rest]
  intro a
  have z := Closed.permanent p (t-288*v.length) (-36) (by decide)
  rw [←run_add,Nat.add_sub_of_le l] at z
  exact Bool.false_ne_true (((Probe.fires _).mp a 0).symm.trans z)

def extended (x : Row) (v : List Op) (s : Bool) : Row :=
  fun i => if i≤0 then load (source v) s i else x i

theorem fits (x : Row) (v : List Op) (s : Bool) :
    Fits (extended x v s) (load (compile (script v)) s) := fun _ l => if_pos l

theorem agree (h : Fits x (install v s)) (l : -23-288*↑v.length+↑t≤i) :
    run x t i=run (extended x v s) t i := by
  induction t generalizing i with
  | zero =>
    rw [run,run,extended]
    split
    · rename_i a
      rw [h i a,install,load,face,face]
      split
      · exact Closed.suffix _ _ _ (by omega) (by omega)
      rfl
    rfl
  | succ t ih =>
    rw [run,run,Rule30.step,Rule30.step,ih (i:=i-1) (by omega),
      ih (i:=i) (by omega),ih (i:=i+1) (by omega)]

theorem raw (h : Fits x (install v s)) (n : Nat) (l : n≤v.length) :
    run x (288*n) (-19)=state (script v) s n := by
  rw [agree h (by omega),Write.raw (fits x v s)]

theorem apply (h : Fits x (install v s)) (n : Nat) (l : n<v.length) :
    run x (288*(n+1)) (-19)=v[n].apply (run x (288*n) (-19)) := by
  rw [raw h _ l,raw h _ (by omega),state,
    show script v n=v[n] by rw [script,List.getElem?_eq_getElem l];rfl]

theorem exact_time (h : Fits x (install v s)) (t : Nat) :
    Probe.detector.fires (run x t) ↔
      ∃n,∃l : n<v.length,t=288*n+96 ∧ v[n]=.read ∧ run x (288*n) (-19)=true := by
  by_cases u : t+13≤288*v.length
  · have e : Probe.detector.fires (run x t) ↔
        Probe.detector.fires (run (extended x v s) t) := by
      rw [Probe.fires,Probe.fires]
      apply forall_congr'
      intro j
      rw [agree h (by omega)]
    rw [e,Write.exact_time (fits x v s)]
    constructor
    · rintro ⟨n,z,g,a⟩
      have l : n<v.length := by omega
      rw [show script v n=v[n] by rw [script,List.getElem?_eq_getElem l];rfl] at g
      exact ⟨n,l,z,g,by rwa [raw h _ (by omega)]⟩
    rintro ⟨n,l,z,g,a⟩
    rw [raw h _ (by omega)] at a
    exact ⟨n,z,by rw [script,List.getElem?_eq_getElem l];exact g,a⟩
  have e : ¬Probe.detector.fires (run x t) := by
    by_cases l : 288*v.length≤t
    · exact silent h l
    intro a
    have q := Probe.center a
    have z : Probe.Center (run (extended x v s) t) := by
      intro j
      rw [←agree h (by omega)]
      exact q j
    have r : run (extended x v s) t (-12)=false := by
      rw [←agree h (by omega)]
      exact (Probe.fires _).mp a 24
    have := center_time (fits x v s) t z r
    omega
  exact ⟨fun p => (e p).elim,fun ⟨_,_,_,_⟩ => by omega⟩

end Rule30.LampStop.Borrow.Toggle.Write.Finite
