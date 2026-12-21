import Rule30.ComplexitySharedProgram

/-! The two sizes are for a particular endpoint and for any endpoint.
A unit is a word of ten ordinary commands. -/
namespace Rule30.Complexity.Uniform.Route.Shared
open Actions (Cell)
open ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel.Field.Pair.Prime
open Positive
set_option maxHeartbeats 2800000
set_option Elab.async false
variable {α : Type} {n : Nat}

def units (n : Nat) (f : Bool) : Nat → Bool → Nat
  | 0,z => if z then 1 else n
  | d+1,z =>
    (if f then 1 else units n f d false) +
    n*(units n f d z + units n f d true + units n f d z)

def count (n : Nat) (f : Bool) (d : Nat) (z : Bool) := 10*units n f d z
def head (n : Nat) (f : Bool) (d : Nat) := if f then 10 else count n f d false
def group (n : Nat) (f : Bool) (d : Nat) (z : Bool) :=
  count n f d z + count n f d true + count n f d z

theorem step (n : Nat) (f : Bool) (d : Nat) (z : Bool) :
    count n f (d+1) z=head n f d+n*group n f d z := by
  unfold count
  rw [units,Nat.mul_add,Nat.mul_left_comm 10 n,Nat.mul_add 10 _ (units _ _ _ z),Nat.mul_add 10 (units n f d z) (units n f d true)]
  cases f <;> rfl

theorem positive (n : Nat) (a : 0<n) (f : Bool) (d : Nat) (z : Bool) :
    0<count n f d z := by
  induction d generalizing z with
  | zero => cases z <;> simp [count,units,a]
  | succ d ih =>
    rw [step]
    exact Nat.add_pos_left (by unfold head;split;exact Nat.zero_lt_succ _;exact ih _) _

variable (a : Edges α n) (f : Bool)

theorem ten (m : Drive) (u : Pin α) : (word m u).length=10 := by simp [word]

theorem length (d t : Nat) (x : Fin n) (z : Option (Fin n)) (m : Drive) :
    (program a f d t x z m).length=count n f d z.isSome := by
  induction d generalizing t x z m with
  | zero =>
    cases z with
    | some z => rw [program,ten];rfl
    | none =>
      rw [program,width _ (d:=10) (fun _ => ten _ _),List.length_finRange]
      simp [count,units,Nat.mul_comm]
  | succ d ih =>
    rw [program,List.length_append,width _ (d:=group n f d z.isSome) (by
      intro y
      simp only [three,List.length_append,ih,group]
      rfl),List.length_finRange,step]
    unfold head
    split
    · rw [ten]
    · rw [ih];rfl

theorem size (d t : Nat) (x z : Fin n) :
    (script a f d t x z).length=count n f d true+1 := by
  rw [script,List.length_append,length];rfl

def time (n : Nat) (f : Bool) (d : Nat) := clock (count n f d true+1)

theorem cost (n : Nat) (f : Bool) (d : Nat) :
    time n f d=6792+67800*units n f d true := by
  unfold time clock count
  omega

end Rule30.Complexity.Uniform.Route.Shared
