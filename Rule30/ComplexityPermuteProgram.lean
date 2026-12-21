import Rule30.ComplexityPermuteSweep
import Rule30.ComplexityRouteProduct

/-! Follow a permutation product with n right calls and n+1 left calls
at every doubling. All input occurrences are single positive pins.
The targets are allowed to coincide, making a neutral query. -/
namespace Rule30.Complexity.Uniform.Route.Permute
open Actions (Cell)
open ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel.Field.Pair.Prime
open Positive
set_option maxHeartbeats 5000000
set_option Elab.async false
variable {α : Type} {n : Nat}

abbrev Layers (n : Nat) := Nat → Fin n → Fin n

def go (f : Layers n) : Nat → Nat → Fin n → Fin n
  | 0,t,x => f t x
  | d+1,t,x => go f d (t+2^d) (go f d t x)

theorem perm (f : Layers n) (b : ∀t,Bij (f t)) (d t : Nat) : Bij (go f d t) := by
  induction d generalizing t with
  | zero => exact b t
  | succ d ih => exact compose (ih t) (ih (t+2^d))

variable (a : Edges α n) (f : Layers n) (v : α → Bool)

def Matrix := ∀t x y,load v (a t x y)=decide (f t x=y)

def edge (t : Nat) (x : Fin n) : End n → Pin α
  | none => .z
  | some z => a t x z

def program : Nat → Nat → Fin n → Mode → Hue → End n → End n → Plan α
  | 0,t,x,m,h,p,q => word m h (edge a t x p) (edge a t x q)
  | d+1,t,x,m,h,p,q => combine m h p q (program d t x (next m) (spin m))
      (fun y => program d (t+2^d) y m (prep m h) p q)

def query (d t : Nat) (x z : Fin n) := program a d t x 0 1 (some z) none
def script (d t : Nat) (x z : Fin n) := query a d t x z ++ [.z]

theorem value (g : Matrix a f v) (t : Nat) (x : Fin n) (p : End n) :
    load v (edge a t x p)=hit p (f t x) := by
  cases p with
  | none => simp [hit,edge];rfl
  | some z => simp [hit,edge,g t x z]

theorem runProgram (g : Matrix a f v) (b : ∀t,Bij (f t)) (d t : Nat)
    (x : Fin n) (m : Mode) (h : Hue) (p q : End n) (i : Cell) :
    execute v (program a d t x m h p q) i=effect m h p q (go f d t x) i := by
  induction d generalizing t x m h p q i with
  | zero => rw [program,run,value a f v g,value a f v g];rfl
  | succ d ih =>
    rw [program,go]
    apply product m h p q (go f d t x) (go f d (t+2^d))
    · exact fun u w j => ih _ _ _ _ u w j
    · exact fun y j => ih _ y _ _ _ _ j
    exact perm f b _ _

theorem answer (g : Matrix a f v) (b : ∀t,Bij (f t)) (d t : Nat) (x z : Fin n) :
    decide (execute v (script a d t x z) 2=2)=decide (go f d t x=z) ∧
    (execute v (query a d t x z) 2≠2 ↔ go f d t x=z) := by
  rw [script,join,query,runProgram a f v g b]
  simp only [effect,hit,Option.some.injEq,reduceCtorEq,decide_false]
  have e := root (decide (go f d t x=z))
  rw [decide_eq_true_eq] at e
  exact e

end Rule30.Complexity.Uniform.Route.Permute
