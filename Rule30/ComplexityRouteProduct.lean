import Rule30.ComplexityRouteList

/-! Product of a sequence of partial functions on n states.
Each entry is supplied as a single pin. A failed transition stays
undefined. All matrices need at most one high entry per row. -/
namespace Rule30.Complexity.Uniform.Route
open Actions (Cell)
open ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel.Field.Pair.Prime
open Positive
set_option maxHeartbeats 6000000
set_option maxRecDepth 9500
set_option Elab.async false
variable {α : Type} {n d : Nat}

abbrev Edges (α : Type) (n : Nat) := Nat → Fin n → Fin n → Pin α
abbrev Next (n : Nat) := Nat → Fin n → Option (Fin n)

variable (v : α → Bool) (a : Edges α n) (f : Next n)

def Graph := ∀t x y, load v (a t x y)=decide (f t x=some y)

/-- Run for exactly 2^d steps beginning at layer t. -/
def go : Nat → Nat → Fin n → Option (Fin n)
  | 0,t,x => f t x
  | d+1,t,x => (go d t x).bind (go d (t+2^d))

def meet (l r : Drive → Plan α) (m : Drive) : Plan α :=
  let e := code m
  l e.a ++ r e.b ++ l e.c ++ r e.d

def product : Nat → Nat → Fin n → Fin n → Drive → Plan α
  | 0,t,x,z,m => (List.range 10).map (put m (a t x z))
  | d+1,t,x,z,m =>
    (List.finRange n).flatMap (fun y =>
      meet (product d t x y) (product d (t+2^d) y z) m)

def stride (n d : Nat) := 10*(4*n)^d

theorem scale (n d : Nat) : stride n (d+1)=n*(4*stride n d) := by
  unfold stride
  rw [Nat.pow_succ,←Nat.mul_assoc,Nat.mul_comm _ (4*n),Nat.mul_comm 4 n,Nat.mul_assoc]

theorem length (d t : Nat) (x z : Fin n) (m : Drive) :
    (product a d t x z m).length=stride n d := by
  induction d generalizing t x z m with
  | zero => simp [product,stride]
  | succ d ih =>
    rw [product,width _ (d:=4*stride n d) (by
      intro y
      simp only [meet,List.length_append,ih]
      omega),List.length_finRange,scale]

theorem apply (h : Graph v a f) (d t : Nat) (x z : Fin n) (m : Drive) (i : Cell) :
    execute v (product a d t x z m) i=flip m (decide (go f d t x=some z)) i := by
  induction d generalizing t x z m i with
  | zero => rw [product,run,h,go]
  | succ d ih =>
    rw [product,go]
    apply choose
    intro y j
    simp only [meet,join,ih]
    exact mul m _ _ _

def script (d t : Nat) (x z : Fin n) : Plan α := product a d t x z 0 ++ [.z]

theorem size (d t : Nat) (x z : Fin n) :
    (script a d t x z).length=stride n d+1 := by
  rw [script,List.length_append,length];rfl

theorem finish (h : Graph v a f) (d t : Nat) (x z : Fin n) :
    decide (execute v (script a d t x z) 2=2)=decide (go f d t x=some z) := by
  rw [script,join,apply v a f h]
  exact top _

def time (n d : Nat) := clock (stride n d+1)

theorem cost (n d : Nat) : time n d=6792+67800*(4*n)^d := by
  unfold time clock stride
  omega

end Rule30.Complexity.Uniform.Route
