import Rule30.MovingReelNine

/-!
The same physical site supplies every original timing bit and three
zeros at every request before the end of the tape. The measured bit
specifies the exact delay until the suffix is ready.
-/
namespace Rule30.MovingReel.Nine
open Rotor.Front.Pair.Compass.Queue.Flare (lit)
open HiddenTile.Ivy.Fifo (Word)
open Sieve (field slot push ticks)
open Horn (Open Live span)

variable {z y : Row} {n i t : Nat} {b : Bool} {e u w : Word}

theorem stage (f : Live z (field y n (block b++w))) (a : Open y) :
    Live (run z 11) (push (slot (n+1) b)
      (field y (n+2) ([false,false,false,false,false,false]++w))) := by
  change Live z (push none (field y (n+1) (b::([false,false,false,false,false,false]++w)))) at f
  exact f.next (a.field _ _)

theorem single (f : Live z (field y n (block b++w))) (a : Open y) :
    letters z 0=b := by
  have h := read (stage f a) (a.field _ _)
  rw [←run_add] at h
  exact h

theorem silent (f : Live z (field y n (block b++w))) (a : Open y) (l : t<3)
    (r : i<1+b.toNat) : atPin z i t=false := by
  by_cases e : i=0
  · subst i
    change Live z (push none (field y (n+1) (b::([false,false,false,false,false,false]++w)))) at f
    rw [atPin,Nat.mul_zero,Nat.zero_add]
    exact gap f (a.field _ _) l
  have h : b=true := by cases b; simp at r;omega; rfl
  subst b
  rw [atPin,show 88*i+t=11+(77+t) by simp at r;omega,run_add]
  exact middle (stage f a) (a.field _ _) l

theorem low (f : Live z (field y n (tape e))) (a : Open y) (r : i<cost e) (l : t<3) :
    atPin z i t=false := by
  induction e generalizing z n i with
  | nil => change i<0 at r;omega
  | cons b e ih =>
    rw [tape,List.flatMap_cons,←tape] at f
    rw [cons] at r
    by_cases h : i<1+b.toNat
    · exact silent f a l h
    have q := ih (i:=i-(1+b.toNat)) (cut f a) (by omega)
    rw [atPin,←run_add,show 88*(1+b.toNat)+(88*(i-(1+b.toNat))+t)=88*i+t by omega] at q
    exact q

theorem dark (f : Live z (field y n (tape e))) (a : Open y) :
    ∀k<88*cost e,¬lit (run z k) := by
  rw [←time]
  exact fun _ l=>f.dark a l

theorem record (f : Live z (field y n (tape (u++b::w)))) (a : Open y) :
    letters z (cost u)=b ∧
    Live (run z (88*(cost u+(1+(letters z (cost u)).toNat))))
      (field y (n+8*u.length+8) (tape w)) := by
  rw [tape,List.flatMap_append,←tape,append,mult,List.flatMap_cons,←tape] at f
  have q := after f (a.field _ _)
  rw [time] at q
  have g := single q a
  rw [letters,←run_add] at g
  have d : letters z (cost u)=b := g
  refine ⟨d,?_⟩
  rw [d,Nat.mul_add,run_add]
  exact cut q a

end Rule30.MovingReel.Nine
