import Rule30.CompassShuttleProbe

/-!
A total finite check replaces the original time-comparison trace.
At a candidate stop the cursor position is compared only to zero.
-/

namespace Rule30.Rotor.Front.Pair.Compass.Shuttle
open HeadPilot (q)
open Pulse (Word)
open Ring (popAt row)
open Queue (someUpTo anyBound)

def writeAt (j : Nat) (x : Row) (d : Option Counts) (t : Nat) :=
  match d with
  | none => decide (t=0)
  | some c =>
    (x 2 && q.marksAt (4*j) c.fresh x t) ||
    someUpTo t fun k => someUpTo t fun a =>
      findAt (a+1) x k a && someUpTo (t-a) fun e =>
        q.marksAt (4*k) c.reverse (q.after x a) e && dockAt a e (t-a-e)

theorem writeCheck (j : Nat) (w : Word) (d : Option Counts) (t : Nat) :
    writeAt j (row j w) d t=true ↔ Write (row j w) d t := by
  cases d with
  | none =>
    rw [writeAt,decide_eq_true_eq]
    constructor
    · rintro rfl;exact .idle
    intro e;cases e;rfl
  | some c =>
    simp only [writeAt,Bool.or_eq_true,Bool.and_eq_true,anyBound,q.counted,dockCheck,
      findCheck (Nat.lt_succ_self _)]
    constructor
    · rintro (⟨z,g⟩|⟨k,_,a,ha,g,e,he,u,v⟩)
      · exact .fresh z (Ring.touch ..) g
      have r := Write.sweep (c:=c) g u v
      rwa [show a+e+(t-a-e)=t by omega] at r
    intro r
    cases r with
    | fresh z p a =>
      have f := q.unique p (Ring.touch j w)
      rw [f] at a
      exact .inl ⟨z,a⟩
    | @sweep _ k a e r g u v =>
      have := bound g
      exact .inr ⟨k,by omega,a,by omega,g,e,by omega,u,
        by rw [show a+e+r-a-e=r by omega];exact v⟩

def eventAt (d : Bank) (x : Row) (t : Nat) :=
  someUpTo t fun j => someUpTo t fun a => popAt x j a &&
    writeAt (j+1) (q.after x a) (choose d x) (t-a)

theorem eventCheck (j : Nat) (w : Word) (d : Bank) (t : Nat) :
    eventAt d (row j w) t=true ↔ Event d (row j w) t := by
  simp only [eventAt,anyBound,Bool.and_eq_true,Ring.popCheck]
  constructor
  · rintro ⟨i,_,a,ha,g,v⟩
    obtain ⟨rfl,_,_,z⟩ := Ring.bounded g
    rw [z,writeCheck] at v
    rw [←z] at v
    exact ⟨_,_,_,g,v,by omega⟩
  rintro ⟨i,a,e,g,v,rfl⟩
  obtain ⟨rfl,f,_,z⟩ := Ring.bounded g
  refine ⟨_,by omega,a,by omega,g,?_⟩
  rw [z,writeCheck,Nat.add_sub_cancel_left,←z]
  exact v

end Rule30.Rotor.Front.Pair.Compass.Shuttle
