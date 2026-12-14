import Rule30.CompassPilotMask

/-!
A binary triangular elimination. Compute the coefficients solely
from the two reference traces. Every later translate of the source
trace is then decoded by exactly the same sequence of mask bits.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Pilot
open Pulse (Word)

def solve : Nat → Trace → Trace → Word
  | 0, _, y => [y 0]
  | n+1, x, y =>
    let m := solve n (delta x) (delta y) ++ [false]
    if weighted m x 0=y 0 then m else combine m (basis (n+1))

theorem length (n : Nat) (x y : Trace) : (solve n x y).length=n+1 := by
  induction n generalizing x y with
  | zero => rfl
  | succ n ih =>
    rw [solve]
    split <;> simp [ih,width,long]

theorem flip {f g : Trace} (h : delta f=delta g) (p : f 0≠g 0) :
    (fun t => !f t)=g := by
  apply equal
  · rw [←h]
    funext t
    exact (by decide : ∀ a b : Bool, ((!a) ^^ (!b))=(a ^^ b)) _ _
  exact (by decide : ∀ a b : Bool, a≠b → (!a)=b) _ _ p

theorem solves (n : Nat) (x y : Trace)
    (a : ∀ t, difference n x t=true) (b : ∀ t, difference n y t=true) :
    weighted (solve n x y) x=y := by
  induction n generalizing x y with
  | zero =>
    funext t
    change ∀ t, x t=true at a
    change ∀ t, y t=true at b
    simp [solve,weighted,a,b]
  | succ n ih =>
    let m := solve n (delta x) (delta y) ++ [false]
    have h : delta (weighted m x)=delta y := by
      rw [←commute]
      unfold m
      rw [padding]
      exact ih _ _ a b
    have p : m.length=(basis (n+1)).length := by simp [m,length,long]
    rw [solve]
    change weighted (if weighted m x 0=y 0 then m else combine m (basis (n+1))) x=y
    split
    · exact equal h (by assumption)
    rename_i e
    funext t
    rw [xor _ _ _ _ p,effects,a,Bool.xor_true]
    exact congrFun (flip h e) t

def mask (x : Trace) (k : Nat) := solve (2^k) x (fun n => n.testBit k)

theorem countMask (x : Trace) (k : Nat) : (mask x k).length=2^k+1 := length ..

theorem bit {x : Trace} {k : Nat} (h : Anti x k) (t : Nat) :
    weighted (mask x k) x t=t.testBit k :=
  congrFun (solves _ _ _ (top h) (top (bitAnti k))) t

end Rule30.Rotor.Front.Pair.Compass.Pilot
