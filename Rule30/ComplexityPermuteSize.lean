import Rule30.ComplexityPermuteProgram

/-! A flat description of the shared boundaries, and the exact
number of physical commands. -/
namespace Rule30.Complexity.Uniform.Route.Permute
open ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel.Field.Pair.Prime
open Positive
set_option maxHeartbeats 3200000
set_option Elab.async false
variable {α : Type} {n : Nat}

def previous : Nat → End n
  | 0 => none
  | j+1 => if h : j<n then some ⟨j,h⟩ else none

variable (l : Left α n) (r : Right α n)

def block (y : Fin n) := l (some y) (previous y.val) ++ r y

theorem flatten (ys : List (Fin n)) (a : Nat) (g : ∀j (h : j<ys.length),(ys[j]).val=a+j) :
    body l r (previous a) ys =
      ys.flatMap (block l r) ++ l none (previous (a+ys.length)) := by
  induction ys generalizing a with
  | nil => simp [body]
  | cons y ys ih =>
    have e : y.val=a := by simpa using g 0 (by simp)
    have b : previous (n:=n) (a+1)=some y := by
      rw [←e,previous,dif_pos y.isLt]
    have z : ∀j (h : j<ys.length),(ys[j]).val=a+1+j := by
      intro j h
      have z := g (j+1) (by simpa)
      rw [List.getElem_cons_succ] at z
      exact z.trans (by omega)
    have q := ih (a+1) z
    rw [b] at q
    rw [body,q,List.flatMap_cons,block,List.append_assoc,List.length_cons,e,
      show a+(ys.length+1)=a+1+ys.length by omega]
    simp only [List.append_assoc]

theorem flat :
    body l r none (List.finRange n) =
      (List.finRange n).flatMap (block l r) ++ l none (previous n) := by
  have z := flatten l r (List.finRange n) 0 (by
    intro j h
    rw [List.getElem_finRange]
    simp)
  rw [List.length_finRange,Nat.zero_add] at z
  exact z

def units (n : Nat) : Nat → Nat
  | 0 => 1
  | d+1 => (2*n+1)*units n d+1

def count (n d : Nat) := 15*units n d

theorem positive (n d : Nat) : 0<count n d := by
  cases d <;> simp [count,units]

theorem scale (n d : Nat) : count n (d+1)=n*(count n d+count n d)+count n d+15 := by
  unfold count
  rw [units,Nat.mul_add,← Nat.mul_assoc _ (2*n+1),Nat.mul_add 15 (2*n) 1]
  simp only [Nat.mul_one,Nat.add_mul,show 2*n=n+n by omega,Nat.mul_add,Nat.mul_comm,
    Nat.mul_assoc,Nat.mul_left_comm]
  omega

theorem fifteen (m : Mode) (h : Hue) (p q : Pin α) : (word m h p q).length=15 := by
  simp [word]

variable (a : Edges α n)

theorem length (d t : Nat) (x : Fin n) (m : Mode) (h : Hue) (p q : End n) :
    (program a d t x m h p q).length=count n d := by
  induction d generalizing t x m h p q with
  | zero => rw [program,fifteen];rfl
  | succ d ih =>
    rw [program,combine,flat,List.length_append,List.length_append,
      width _ (d:=count n d+count n d) (by
        intro y
        rw [block,List.length_append,ih,ih]),List.length_finRange,ih,fifteen,scale]

theorem size (d t : Nat) (x z : Fin n) :
    (script a d t x z).length=count n d+1 := by
  rw [script,query,List.length_append,length];rfl

def time (n d : Nat) := clock (count n d+1)

theorem ticks (n d : Nat) : time n d=6792+101700*units n d := by
  unfold time count clock
  omega

end Rule30.Complexity.Uniform.Route.Permute
