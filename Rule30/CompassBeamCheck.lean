import Rule30.CompassBeamMeasure

/-!
Finite observations. Earlier measurements from the survivor launch
are never compared with the return row. The mismatch pattern is
the same at every address. The site is selected by the observer.
-/

namespace Rule30.Rotor.Front.Pair.Compass.Beam
open Pulse (Word)
open HeadPilot (q live)
open Ring (scale row launch)
open Shuttle (Counts)
open Queue (someUpTo anyBound)

def watchAt (x : Row) (a : Nat) (r : Int) (t : Nat) :=
  decide (a≤t) && trigger (run x t) r &&
    (List.range t).all fun u => decide (u<a) || !trigger (run x u) r

theorem watchCheck (x : Row) (a : Nat) (r : Int) (t : Nat) :
    watchAt x a r t=true ↔ Watch x a r t := by
  simp only [watchAt,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,
    List.mem_range,Bool.or_eq_true,Bool.not_eq_true',Watch]
  constructor
  · rintro ⟨⟨u,v⟩,h⟩
    exact ⟨u,v,fun i p b => (h i b).resolve_left (by omega)⟩
  rintro ⟨u,v,h⟩
  refine ⟨⟨u,v⟩,?_⟩
  intro i z
  by_cases b : i<a
  · exact .inl b
  exact .inr (h i (by omega) z)

def probeAt (x : Row) (k a c d t : Nat) :=
  let w := span (radius k) (run x (32*a))
  watchAt x (32*a) (site c d w) (32*t)

theorem probeCheck {s a k : Nat} (g : s+a≤scale k*208) (c d t : Nat) :
    probeAt (live s) k a c d t=true ↔ Probe (live s) a c d t := by
  rw [probeAt,size g,watchCheck]
  constructor
  · exact fun h => ⟨_,atStrobe ..,h⟩
  rintro ⟨w,e,z⟩
  rw [only e (atStrobe ..)] at z
  exact z

theorem scanSize {j k a : Nat} {w : Word} (g : Shuttle.Find (row j w) k a) :
    launch j w+a≤scale k*208 := by
  by_cases z : w=[]
  · rw [z] at g
    have := Shuttle.active g
    rw [Ring.empty] at this;contradiction
  obtain ⟨u,b,rfl⟩ := Ring.final w z
  obtain ⟨_,v⟩ := Shuttle.found.mp g
  exact Nat.le_of_eq (Ring.reaches v).2.2

def writeAt (j : Nat) (x : Row) (d : Option Counts) (t : Nat) :=
  match d with
  | none => decide (t=0)
  | some c =>
    if x 2 then probeAt x j 0 c.fresh 26 t else
      someUpTo t fun k => someUpTo t fun a =>
        Shuttle.findAt (a+1) x k a && probeAt x k a c.reverse 208 t

theorem writeCheck (j : Nat) (w : Word) (d : Option Counts) (t : Nat) :
    writeAt j (row j w) d t=true ↔ Write (row j w) d t := by
  cases d with
  | none =>
    rw [writeAt,decide_eq_true_eq]
    constructor
    · rintro rfl;exact .idle
    intro e;cases e;rfl
  | some c =>
    rw [writeAt]
    split
    · rename_i h
      have z : w=[] := List.isEmpty_iff.mp (by rwa [←Ring.empty j])
      subst w
      rw [row,probeCheck (freshSize j)]
      constructor
      · exact Write.fresh h
      intro g
      cases g with
      | fresh _ p => exact p
      | sweep u _ => exact False.elim ((by decide : true≠false) (h.symm.trans (Shuttle.active u)))
    rename_i h
    simp only [anyBound,Bool.and_eq_true,Shuttle.findCheck (Nat.lt_succ_self _)]
    constructor
    · rintro ⟨k,_,a,_,g,p⟩
      exact .sweep g ((probeCheck (scanSize g) ..).mp p)
    intro e
    cases e with
    | fresh z _ => contradiction
    | @sweep _ k a _ g p =>
      have := Shuttle.bound g
      have a₁ : 32*a≤32*t := by obtain ⟨_,_,w⟩ := p;exact w.1
      exact ⟨k,by omega,a,by omega,g,(probeCheck (scanSize g) ..).mpr p⟩

end Rule30.Rotor.Front.Pair.Compass.Beam
