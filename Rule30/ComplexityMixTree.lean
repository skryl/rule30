import Rule30.ComplexityMixProduct

/-!
A balanced disjunction on the same input pins as the masked products.
Unused leaves repeat the first supplied program. Including the fixed
cost of negation, the exact length plus fourteen scales by six per level.
-/
namespace Rule30.Complexity.Uniform.Mix
set_option maxHeartbeats 4000000
set_option maxRecDepth 7800
set_option Elab.async false
variable {α β γ : Type} {n b : Nat}

open Parity (Program)
open Positive
variable {k d j : Nat}

def invert (p : Program α) := p.plus (Program.leaf .o)
def either (p q : Program α) := invert ((invert p).times (invert q))

theorem either_value (v : α → Bool) (p q : Program α) :
    (either p q).value v=(p.value v || q.value v) := by
  change (((p.value v ^^ true) && (q.value v ^^ true)) ^^ true)=_
  cases p.value v <;> cases q.value v <;> rfl

theorem either_size (p q : Program α) (e : p.length=q.length) :
    (either p q).length+14=(p.length+14)*6 := by
  change 3*((p.length+10)+(q.length+10))+10+14=_
  omega

def tree (p : Nat → Program α) : Nat → Nat → Program α
  | 0,j => p j
  | d+1,j => either (tree p d j) (tree p d (j+2^d))

theorem leaves (p : Nat → Program α) (v : α → Bool) (d j : Nat) :
    (tree p d j).value v=true ↔ ∃i,j≤i ∧ i<j+2^d ∧ (p i).value v=true := by
  induction d generalizing j with
  | zero =>
    rw [tree,Nat.pow_zero]
    constructor
    · intro h;exact ⟨j,Nat.le_refl _,by omega,h⟩
    rintro ⟨i,a,b,h⟩
    rwa [show j=i by omega]
  | succ d ih =>
    rw [tree,either_value,Bool.or_eq_true,ih,ih,Nat.pow_succ]
    constructor
    · rintro (⟨i,a,b,h⟩|⟨i,a,b,h⟩) <;> exact ⟨i,by omega,by omega,h⟩
    rintro ⟨i,a,b,h⟩
    by_cases e : i<j+2^d
    · exact .inl ⟨i,a,e,h⟩
    exact .inr ⟨i,by omega,by omega,h⟩

theorem tree_size (p : Nat → Program α) (e : ∀i,(p i).length+14=k) (d j : Nat) :
    (tree p d j).length+14=k*6^d := by
  induction d generalizing j with
  | zero => rw [tree,e,Nat.pow_zero,Nat.mul_one]
  | succ d ih =>
    rw [tree,either_size _ _ (by have a:=ih j;have b:=ih (j+2^d);omega),
      ih,Nat.pow_succ,Nat.mul_assoc]

def index (r : Fin n) (j : Nat) : Fin n := if h : j<n then ⟨j,h⟩ else r
def reduce (r : Fin n) (p : Fin n → Program α) (d : Nat) := tree (fun j=>p (index r j)) d 0

theorem reduce_value (v : α → Bool) (r : Fin n) (p : Fin n → Program α)
    (e : n≤2^d) : (reduce r p d).value v=true ↔ ∃i,(p i).value v=true := by
  rw [reduce,leaves]
  constructor
  · rintro ⟨j,_,_,u⟩
    exact ⟨_,u⟩
  rintro ⟨i,h⟩
  refine ⟨i.val,Nat.zero_le _,by omega,?_⟩
  rw [index,dif_pos i.isLt]
  exact h

theorem reduce_size (r : Fin n) (p : Fin n → Program α) (e : ∀i,(p i).length+14=k)
    (d : Nat) : (reduce r p d).length+14=k*6^d :=
  tree_size _ (fun j=>e (index r j)) _ _

end Rule30.Complexity.Uniform.Mix
