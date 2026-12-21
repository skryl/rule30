import Rule30.ComplexityParityData

/-!
XOR costs a concatenation. Multiplication costs three visits per
child, in alternating order. The template, the length and its address
operation are all independent of the input values.
-/
namespace Rule30.Complexity.Uniform.Parity
open Actions (Cell)
open ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel.Field.Pair.Prime
open Positive
set_option maxHeartbeats 6000000
set_option maxRecDepth 9500
set_option Elab.async false
variable {α : Type} {n d : Nat}

structure Program (α : Type) where
  length : Nat
  pins : Swap → Plan α
  value : (α → Bool) → Bool
  size : ∀m, (pins m).length=length
  sound : ∀v m i, execute v (pins m) i=flip m (value v) i

namespace Program

def leaf (p : Pin α) : Program α where
  length := 10
  pins m := (List.range 10).map (put m p)
  value v := load v p
  size m := by simp
  sound v m i := run m v p i

def zero : Program α where
  length := 0
  pins _ := []
  value _ := false
  size _ := rfl
  sound _ _ _ := rfl

def plus (p q : Program α) : Program α where
  length := p.length+q.length
  pins m := p.pins m ++ q.pins m
  value v := p.value v ^^ q.value v
  size m := by rw [List.length_append,p.size,q.size]
  sound v m i := by rw [join,p.sound,q.sound,add]

def times (p q : Program α) : Program α where
  length := 3*(p.length+q.length)
  pins m :=
    let t := code m
    p.pins t.a ++ q.pins t.b ++ p.pins t.c ++ q.pins t.d ++ p.pins t.e ++ q.pins t.f
  value v := p.value v && q.value v
  size m := by simp only [List.length_append,p.size,q.size]; omega
  sound v m i := by
    simp only [join,p.sound,q.sound]
    exact mul m _ _ _

def sum {β : Type} (p : β → Program α) : List β → Program α
  | [] => zero
  | x::xs => (p x).plus (sum p xs)

theorem sum_size {β : Type} (p : β → Program α) (l : List β)
    (s : ∀i,(p i).length=n) : (sum p l).length=l.length*n := by
  induction l with
  | nil => rw [sum,List.length_nil,Nat.zero_mul];rfl
  | cons x xs ih =>
    change (p x).length+(sum p xs).length=_
    rw [ih,s,List.length_cons,Nat.succ_mul,Nat.add_comm]

def commands (p : Program α) := p.pins 0 ++ [.z]

theorem finish (p : Program α) (v : α → Bool) :
    decide (execute v p.commands 2=2)=p.value v := by
  rw [commands,join,p.sound]
  exact top _

def select (p : Program α) (i : Nat) : Pin α :=
  if h : i<p.commands.length then p.commands[i] else .z

def wire (p : Program α) := grid (p.length+1) p.select

def time (p : Program α) := clock (p.length+1)

theorem physical (p : Program α) (v : α → Bool) :
    Balanced.predict p.time (fun j=>load v (p.wire j.val))=p.value v := by
  have h := regular v p.commands p.select
    (fun _ h=>dif_pos h)
  rw [p.finish,show p.commands.length=p.length+1 by rw [commands,List.length_append,p.size];rfl] at h
  exact h

end Program
end Rule30.Complexity.Uniform.Parity
