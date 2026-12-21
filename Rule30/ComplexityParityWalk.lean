import Rule30.ComplexityParityProgram

/-!
An entry of a product of 2^d square Boolean matrices over GF(2).
Equivalently, count all paths from x to z crossing 2^d layers and
read the least significant bit of that natural number. Parallel
paths cancel in pairs, including when they meet and then split again.
-/
namespace Rule30.Complexity.Uniform.Parity
open Actions (Cell)
open ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel.Field.Pair.Prime
open Positive
set_option maxHeartbeats 6000000
set_option maxRecDepth 9500
set_option Elab.async false
variable {α : Type} {n d : Nat}

abbrev Link (n : Nat) := Nat × Fin n × Fin n

def low (i : Nat) := decide (i%2=1)

theorem low_add (i j : Nat) : low (i+j)=(low i ^^ low j) := by
  unfold low
  rw [Nat.add_mod]
  have h : ∀a b : Fin 2,decide ((a.val+b.val)%2=1) =
      (decide (a.val=1) ^^ decide (b.val=1)) := by decide
  exact h ⟨i%2,by omega⟩ ⟨j%2,by omega⟩

theorem low_mul (i j : Nat) : low (i*j)=(low i && low j) := by
  unfold low
  rw [Nat.mul_mod]
  have h : ∀a b : Fin 2,decide ((a.val*b.val)%2=1) =
      (decide (a.val=1) && decide (b.val=1)) := by decide
  exact h ⟨i%2,by omega⟩ ⟨j%2,by omega⟩

theorem reduced {β : Type} (f : β → Program α) (g : β → Nat)
    (v : α → Bool) (h : ∀i,(f i).value v=low (g i)) (l : List β) :
    (Program.sum f l).value v=low (l.map g).sum := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    rw [List.map_cons,List.sum_cons,low_add,←h,←ih];rfl

variable (g : Link n → Bool) (v : α → Bool) (a : Link n → Pin α)

def ways : Nat → Nat → Fin n → Fin n → Nat
  | 0,t,x,z => if g (t,x,z) then 1 else 0
  | d+1,t,x,z =>
    ((List.finRange n).map (fun y=> ways d t x y * ways d (t+2^d) y z)).sum

def product : Nat → Nat → Fin n → Fin n → Program α
  | 0,t,x,z => Program.leaf (a (t,x,z))
  | d+1,t,x,z =>
    Program.sum (fun y => (product d t x y).times (product d (t+2^d) y z)) (List.finRange n)

theorem result (d t : Nat) (x z : Fin n) :
    (product a d t x z).value v=low (ways (load v ∘ a) d t x z) := by
  induction d generalizing t x z with
  | zero =>
    change load v (a _) = _
    rw [ways,Function.comp_apply]
    cases load v (a (t,x,z)) <;> rfl
  | succ d ih =>
    rw [product,ways]
    apply reduced
    intro i
    simp only [Program.times,ih,low_mul]

theorem length (d t : Nat) (x z : Fin n) :
    (product a d t x z).length=10*(6*n)^d := by
  induction d generalizing t x z with
  | zero => rw [Nat.pow_zero,Nat.mul_one];rfl
  | succ d ih =>
    rw [product,Program.sum_size (n:=3*(10*(6*n)^d+10*(6*n)^d)) _ _ (by
      intro i; simp only [Program.times,ih]),List.length_finRange,Nat.pow_succ]
    rw [show 3*(10*(6*n)^d+10*(6*n)^d)=6*(10*(6*n)^d) by omega,
      Nat.mul_comm 6 (10*(6*n)^d),Nat.mul_comm n,Nat.mul_assoc,Nat.mul_assoc]

theorem cost (d t : Nat) (x z : Fin n) :
    (product a d t x z).time=6792+67800*(6*n)^d := by
  rw [Program.time,clock,length]
  omega

theorem physical (d t : Nat) (x z : Fin n) :
    let p := product a d t x z
    Balanced.predict p.time (fun j=>load v (p.wire j.val))=
      decide (ways (load v ∘ a) d t x z % 2=1) := by
  dsimp only
  rw [Program.physical,result]
  rfl

end Rule30.Complexity.Uniform.Parity
