import Rule30.CopperBack

/-!
The inverse rule synchronizes on much shorter strips than a
whole Canal link. A half-line can be recovered from seventeen
ticks in the future at a cost of only four links.
-/
namespace Rule30.Copper.GuardCompact
open Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal
open Watched.Control (Pair push)

def walk (p a : Nat) (s : Pair) : Nat → Pair
  | 0 => s
  | n+1 => push (ground (p+1) (a+n)) (walk p a s n)

def Resets (p a b : Nat) :=
  ∀ u v : Bool, walk p a (u,v) (b-a)=field p b

def Strip (x : Row) (d : Int) (p a : Nat) :=
  ∀ i : Nat, a≤i → x (d-↑i)=ground p i

variable {x : Row} {d : Int} {p a b : Nat}

theorem scan (e : Strip (step x) d (p+1) a) (i : Nat) :
    adjacent x d (a+i)=walk p a (adjacent x d a) i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [walk,←ih,←e _ (by omega)]
    unfold adjacent push
    rw [step,show d-↑(a+(i+1):Nat)=d-↑(a+i:Nat)-1 by omega,Int.sub_add_cancel]
    exact Prod.ext ((show ∀ u v w : Bool,
      localRule (localRule u v w) v w=u by decide) _ _ _).symm rfl

theorem extend (l : a≤b) (e : Resets p a b) (z : Pair) (k : Nat) :
    walk p a z (b-a+k)=field p (b+k) := by
  induction k with
  | zero => exact e _ _
  | succ k ih =>
    rw [←Nat.add_assoc,walk,ih,←Nat.add_assoc b k,back,
      show a+(b-a+k)=b+k by omega]

theorem rewind (l : a≤b) (e : Resets p a b)
    (u : Strip (step x) d (p+1) a) : Strip x d p b := by
  intro i h
  have g := scan u (b-a+(i-b))
  rw [extend l e,show a+(b-a+(i-b))=i by omega,Nat.add_sub_of_le h] at g
  exact congrArg Prod.fst g

theorem slip (x : Row) (d : Int) (t : Nat) (l : a≤b) (e : Resets p a b)
    (u : Strip (run x (t+1)) d (p+1) a) : Strip (run x t) d p b := rewind l e u

end Rule30.Copper.GuardCompact
