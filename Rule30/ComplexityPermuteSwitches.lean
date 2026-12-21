import Rule30.ComplexityPermuteLookup
import Rule30.ComplexityPermuteGrowth
import Rule30.ComplexityAlarm

/-! Routing a finite list of positive optional switches. The enable
pins can repeat. Constant identities fill the final incomplete block.
One orbit answers by a timed cell, a second layout by an all-time
stationary signal. The explicit cost is still quasipolynomial. -/
namespace Rule30.Complexity.Uniform.Route.Permute.Link
open ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel.Field.Pair.Prime
open Positive
open Rotor.Cap (detector)
set_option maxHeartbeats 5500000
set_option Elab.async false
variable {α : Type} {n : Nat}

def offset (a : Network α n) (t : Nat) : Network α n := fun i => a (t+i)

theorem offsetAdd (a : Network α n) (i j : Nat) : offset (offset a i) j=offset a (i+j) := by
  funext k
  simp [offset,Nat.add_assoc]

variable (v : α → Bool)
def walk : Network α n → Nat → Fin n → Fin n
  | _,0,x => x
  | a,k+1,x => walk (offset a 1) k (step (a 0) v x)

theorem walkAdd (a : Network α n) (j k : Nat) (x : Fin n) :
    walk v a (j+k) x=walk v (offset a j) k (walk v a j x) := by
  induction j generalizing a x with
  | zero =>
    have e : offset a 0=a := by funext i;simp [offset]
    rw [Nat.zero_add,e];rfl
  | succ j ih =>
    rw [Nat.succ_add,walk,ih,offsetAdd,Nat.add_comm 1 j];rfl

theorem sequential (a : Network α n) (d t : Nat) (x : Fin n) :
    go (layers a v) d t x=walk v (offset a t) (2^d) x := by
  induction d generalizing t x with
  | zero => simp [go,walk,offset,layers]
  | succ d ih =>
    rw [go,ih,ih,Nat.pow_succ,Nat.mul_two,walkAdd,offsetAdd]

abbrev Program (α : Type) (n : Nat) := List (Switch α n)

def route (w : Program α n) (x : Fin n) := w.foldl (fun u s => step s v u) x

def install (w : Program α n) (z : Fin n) : Network α n :=
  fun j => w[j]?.getD ⟨z,z,.z⟩

theorem after (w : Program α n) (z : Fin n) :
    offset (install w z) 1=install w.tail z := by
  funext i
  cases w <;> simp [offset,install,Nat.add_comm 1 i]

theorem untouched (k : Nat) (w : Program α n) (x z : Fin n) (l : w.length≤k) :
    walk v (install w z) k x=route v w x := by
  induction k generalizing w x with
  | zero =>
    have e := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero l)
    subst w
    rfl
  | succ k ih =>
    rw [walk,after,ih _ _ (by rw [List.length_tail];omega)]
    cases w with
    | nil => rfl
    | cons s w => rfl

def raw (w : Program α n) (d : Nat) (x z : Fin n) :=
  grid (count n d+1) (command (install w z) d 0 x z)

theorem both (w : Program α n) (d : Nat) (x z : Fin n) (l : w.length≤2^d) :
    Balanced.predict (time n d) (fun j=>load v (raw w d x z j.val))=decide (route v w x=z) ∧
    (detector.eventually (Alarm.row (query (install w z) d 0 x z) v) ↔ route v w x=z) := by
  have r := answer (install w z) v d 0 x z
  have o : offset (install w z) 0=install w z := by funext i;simp [offset]
  rw [sequential,o,untouched v _ w x z l] at r
  have e := regular v (script (install w z) d 0 x z) (command (install w z) d 0 x z)
    (atPin (install w z) d 0 x z)
  rw [lengthScript,r.1] at e
  rw [Alarm.occurs]
  exact ⟨e,r.2⟩

theorem bound (n d : Nat) : time n d≤6792+2379780*2^(d*(d+1)/2) := by
  rw [ticks,show 2379780=88140*27 by rfl,Nat.mul_assoc]
  exact Nat.add_le_add_left (Nat.mul_le_mul_left _ (uniform n d)) _

end Rule30.Complexity.Uniform.Route.Permute.Link
