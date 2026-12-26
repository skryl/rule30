import Rule30.SuccinctWestPairAlarm

/-! The same receiver finds the first pair that is not 11 in
any finite list. The list is laid out from east to west. Later
pairs cannot disturb this signal. The zero-input case is included. -/
namespace Rule30.Succinct.West.Wave.Pair
open Dock (alarm)
set_option Elab.async false
set_option maxHeartbeats 2100000
attribute [local irreducible] Rule30.run

abbrev Inputs := List (Bool × Bool)

def lay (k : Nat) : Inputs → Row
  | [] => stock
  | (u,v)::w => put k u v (lay (k+1) w)

def full (p : Bool × Bool) := p.1 && p.2

theorem past (k : Nat) (w : Inputs) (i : Int) (l : i<left (k+w.length)+8576) :
    lay k w i=stock i := by
  induction w generalizing k with
  | nil => rfl
  | cons p w ih =>
    rcases p with ⟨u,v⟩
    rw [List.length_cons] at l
    have z : i<left k := by unfold left date at *;omega
    rw [lay,put,if_neg (by omega),if_neg (by omega)]
    exact ih (k+1) (by rw [show k+1+w.length=k+(w.length+1) by omega];exact l)

theorem future (k : Nat) (w : Inputs) (i : Int) (l : left k+11≤i) :
    lay k w i=stock i := by
  induction w generalizing k with
  | nil => rfl
  | cons p w ih =>
    rcases p with ⟨u,v⟩
    rw [lay,put,if_neg (by omega),if_neg (by omega)]
    exact ih (k+1) (by unfold left date at *;omega)

theorem ready (k : Nat) (u v : Bool) (w : Inputs) :
    View (lay k ((u,v)::w)) (left k) (seed u v) :=
  set k u v (fun i l => future (k+1) w i (by unfold left date at *;omega))

theorem skip (k : Nat) (w : Inputs) : lay k ((true,true)::w)=lay (k+1) w := by
  funext i
  by_cases l : i<left k
  · rw [lay,put,if_neg (by omega),if_neg (by omega)]
  have e := future (k+1) w i (by unfold left date at *;omega)
  rw [lay,put,e]
  exact congrFun (idle k) i

theorem skipAll (k : Nat) (a b : Inputs) (e : ∀p∈a,full p=true) :
    lay k (a++b)=lay (k+a.length) b := by
  induction a generalizing k with
  | nil => rfl
  | cons p a ih =>
    rcases p with ⟨u,v⟩
    have g := e (u,v) (by simp)
    simp only [full,Bool.and_eq_true] at g
    rcases g with ⟨rfl,rfl⟩
    rw [List.cons_append,skip,ih (k+1) (fun p l => e p (List.mem_cons_of_mem _ l)),
      List.length_cons,show k+1+a.length=k+(a.length+1) by omega]

theorem locate (k : Nat) (a b : Inputs) (p : Bool × Bool)
    (e : ∀q∈a,full q=true) (f : full p=false) :
    First (lay k (a++p::b)) (date (k+a.length)) := by
  rw [skipAll k _ _ e]
  exact first (ready (k+a.length) p.1 p.2 b) f

theorem scan (k : Nat) (w : Inputs) :
    alarm.eventually (lay k w) ↔ ∃p∈w,full p=false := by
  induction w generalizing k with
  | nil =>
    simp only [lay,Detector.eventually,List.not_mem_nil,false_and,exists_false,iff_false]
    exact fun ⟨t,f⟩ => Dock.dark 260 t f
  | cons p w ih =>
    cases h : full p with
    | false =>
      exact iff_of_true ⟨date k,(first (ready k p.1 p.2 w) h).2⟩ ⟨p,List.mem_cons_self,h⟩
    | true =>
      have g : p=(true,true) := by
        cases p
        simp only [full,Bool.and_eq_true] at h
        rw [h.1,h.2]
      rw [g,skip,ih]
      simp [full]

end Rule30.Succinct.West.Wave.Pair
