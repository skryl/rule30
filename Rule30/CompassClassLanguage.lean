import Rule30.CompassClassTower

/-!
The exceptional recipes give infinitely many pairwise
distinguishable binary prefixes. All other three-entry marked
languages have the uniform finite-state construction above.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Class

open Triad
open Plan (Target)

def begin (t : Target) (h : t.prog.size=3) := tint t h ⟨0,t.prog.positive⟩

def gap (p q : P) := List.replicate (q-p).val false

theorem reached (p q : P) : encode p (gap p q)=(q,[]) := by decide +revert +kernel

def front (t : Target) (h : t.prog.size=3) (w : Word) :=
  gap (begin t h) 0 ++ Trim.input w

def back (p : P) (w : Word) := Trim.input w++gap 0 p

theorem assemble (t : Target) (h : t.prog.size=3) (p : P) (w u : Word) :
    view t h (t.start (front t h w++back p u))=(p,w++u) := by
  rw [view,Target.start]
  simp only [Plan.erase_pack]
  change encode (begin t h) (front t h w++back p u)=_
  rw [front,back,List.append_assoc,joinedAt,reached]
  simp only [List.nil_append]
  rw [joinedAt,Trim.loaded]
  simp only
  rw [joinedAt,Trim.loaded]
  simp only [reached,List.append_nil]

variable (t : Target) (h : t.prog.size=3) (R : Recipe (table t h))

def prefixOf (n : Nat) := front t h (R.X 1 n)
def suffixOf (m : Nat) := back R.base (R.Y 1 m)

theorem inputState (n m : Nat) :
    view t h (t.start (prefixOf t h R n++suffixOf t h R m))=R.config 1 n m := by
  rw [prefixOf,suffixOf,assemble,Recipe.config,unit]
  rfl

theorem distinguished (n m : Nat) :
    language t (prefixOf t h R n++suffixOf t h R m) ↔
      Halts (Triad.step (table t h)) marked (R.config 1 n m) := by
  rw [language,←t.source_start,t.reach_iff,allPasses t h,inputState]

theorem separated (n m : Nat) (k : n<m) :
    language t (prefixOf t h R n++suffixOf t h R m) := by
  rw [distinguished]
  have y := (R.mismatch R.start k).before (Nat.le_refl _)
  rw [Nat.sub_self,First] at y
  exact ⟨n+1,y⟩

theorem matched (n : Nat) : ¬language t (prefixOf t h R n++suffixOf t h R n) := by
  rw [distinguished]
  rintro ⟨k,f⟩
  obtain ⟨i,g⟩ := earliest f
  exact R.tied R.start n i g

theorem nonregular (z : Hard (table t h)) : ¬Regular (language t) := by
  obtain ⟨a,b,v,e,d,k,r,f,u,g⟩ := z
  let Q : Recipe (table t h) := ⟨a,b,k,r,v,e,d,f,u,g⟩
  exact unavailable (matched t h Q) (separated t h Q)

theorem dichotomy : Regular (language t) ↔ ¬Hard (table t h) :=
  ⟨fun f g => nonregular t h g f,regular t h⟩

end Rule30.Rotor.Front.Pair.Compass.Class
