import Rule30.ComplexityPermuteShort

/-! The program for a network of optional transpositions. No
distance restriction is imposed on the two labels of a switch.
Padding equalizes the lengths of queries with different supports. -/
namespace Rule30.Complexity.Uniform.Route.Permute.Link
open Actions (Cell)
open ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel.Field.Pair.Prime
open Positive
set_option maxHeartbeats 5000000
set_option Elab.async false
variable {α : Type} {n : Nat}

def sign (p q : End n) (z : Fin n) : Sign := mark (hit p z) (hit q z)

def leaf (s : Switch α n) (x : Fin n) (m : Mode) (h : Hue) (p q : End n) :=
  gate m h (sign p q x) (sign p q (flip s x)) s.bit

theorem base (s : Switch α n) (v : α → Bool) (x : Fin n) (m : Mode) (h : Hue)
    (p q : End n) (i : Cell) :
    execute v (leaf s x m h p q) i=effect m h p q (step s v x) i := by
  rw [leaf,control,step]
  cases load v s.bit <;> exact normalize ..

def neutral : Plan α := gate 0 0 0 0 .z
def pad : Nat → Plan α
  | 0 => []
  | j+1 => neutral ++ pad j

theorem idle (v : α → Bool) (j : Nat) (i : Cell) : execute v (pad j) i=i := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [pad,join,neutral,control]
    exact ih

def units (n : Nat) : Nat → Nat
  | 0 => 1
  | d+1 => (2*limit n d+1)*units n d+1
def count (n d : Nat) := 13*units n d
def slack (n d k : Nat) := 2*(limit n d-k)*units n d

variable (a : Network α n)

def program : Nat → Nat → Fin n → Mode → Hue → End n → End n → Plan α
  | 0,t,x,m,h,p,q => leaf (a t) x m h p q
  | d+1,t,x,m,h,p,q =>
    let ys := candidates a d (t+2^d) p q
    shortBody m h p q ys (program d t x (next m) (spin m))
      (fun y => program d (t+2^d) y m (prep m h) p q) ++ pad (slack n d ys.length)

def query (d t : Nat) (x z : Fin n) := program a d t x 0 1 (some z) none
def script (d t : Nat) (x z : Fin n) := query a d t x z ++ [.z]

theorem runProgram (v : α → Bool) (d t : Nat) (x : Fin n) (m : Mode) (h : Hue)
    (p q : End n) (i : Cell) :
    execute v (program a d t x m h p q) i=effect m h p q (go (layers a v) d t x) i := by
  induction d generalizing t x m h p q i with
  | zero => exact base ..
  | succ d ih =>
    rw [program,join,idle,go]
    apply result m h p q (go (layers a v) d (t+2^d)) _ v (go (layers a v) d t x)
    · exact fun u w j => ih _ _ _ _ u w j
    · exact fun y j => ih _ y _ _ _ _ j
    · exact perm _ (fun _ => bij _ _) _ _
    · exact (bounded ..).1
    exact reach _ _ _ _ _ _

theorem answer (v : α → Bool) (d t : Nat) (x z : Fin n) :
    decide (execute v (script a d t x z) 2=2)=decide (go (layers a v) d t x=z) ∧
    (execute v (query a d t x z) 2≠2 ↔ go (layers a v) d t x=z) := by
  rw [script,join,query,runProgram]
  simp only [effect,hit,Option.some.injEq,reduceCtorEq,decide_false]
  have e := root (decide (go (layers a v) d t x=z))
  rw [decide_eq_true_eq] at e
  exact e

end Rule30.Complexity.Uniform.Route.Permute.Link
