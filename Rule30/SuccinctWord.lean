import Rule30.Simulation

/-! Finite binary words with nested repetitions. Addressing a word
never calls the expansion function. Repetitions may have zero copies,
and the block itself may be empty. -/
namespace Rule30.Succinct

inductive Word where
  | lit (bits : List Bool)
  | join (left right : Word)
  | copies (count : Nat) (block : Word)
  deriving Repr, DecidableEq

namespace Word
set_option Elab.async false

def expand : Word → List Bool
  | lit u => u
  | join u v => expand u ++ expand v
  | copies n w => (List.replicate n (expand w)).flatten

def width : Word → Nat
  | lit u => u.length
  | join u v => width u + width v
  | copies n w => n * width w

def lookup : Word → Nat → Option Bool
  | lit u,i => u[i]?
  | join u v,i => if i < width u then lookup u i else lookup v (i-width u)
  | copies n w,i => if i < n * width w then lookup w (i % width w) else none

def bit (w : Word) (i : Nat) : Bool := (lookup w i).getD false

def zeros (n : Nat) : Word := copies n (lit [false])

theorem repeated_length (u : List Bool) (n : Nat) :
    (List.replicate n u).flatten.length = n * u.length := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.replicate_succ,List.flatten_cons,List.length_append,ih,Nat.succ_mul,Nat.add_comm]

theorem repeated_lookup (u : List Bool) (n i : Nat) (h : i<n*u.length) :
    (List.replicate n u).flatten[i]? = u[i%u.length]? := by
  induction n generalizing i with
  | zero => simp at h
  | succ n ih =>
    rw [List.replicate_succ,List.flatten_cons]
    by_cases e : i<u.length
    · rw [List.getElem?_append_left e,Nat.mod_eq_of_lt e]
    rw [List.getElem?_append_right (by omega),Nat.mod_eq_sub_mod (by omega)]
    rw [Nat.succ_mul] at h
    exact ih _ (by omega)

@[simp] theorem length (w : Word) : w.expand.length=w.width := by
  induction w with
  | lit => rfl
  | join _ _ a b => rw [expand,List.length_append,a,b,width]
  | copies _ _ a => rw [expand,repeated_length,a,width]

theorem exact_lookup (w : Word) (i : Nat) : w.lookup i = w.expand[i]? := by
  induction w generalizing i with
  | lit => rfl
  | join u v a b =>
    rw [lookup,expand]
    by_cases h : i<u.width
    · rw [if_pos h,List.getElem?_append_left (by rwa [length]),a]
    rw [if_neg h,List.getElem?_append_right (by rw [length];omega),length,b]
  | copies n w ih =>
    rw [lookup,expand]
    split
    · rw [repeated_lookup _ _ _ (by rwa [length]),length,ih]
    rw [List.getElem?_eq_none (by rw [repeated_length,length];omega)]

theorem in_range (w : Word) (i : Nat) (h : i<w.width) :
    w.bit i=w.expand[i]'(by rwa [length]) := by
  rw [bit,exact_lookup,List.getElem?_eq_getElem (by rwa [length])]
  rfl

theorem outside (w : Word) (i : Nat) (h : w.width≤i) : w.bit i=false := by
  rw [bit,exact_lookup,List.getElem?_eq_none (by rwa [length])]
  rfl

theorem copies_bit (n : Nat) (w : Word) (i : Nat) (h : i<n*w.width) :
    (copies n w).bit i=w.bit (i%w.width) := by
  rw [bit,lookup,if_pos h]
  rfl

theorem zeros_expand (n : Nat) : (zeros n).expand=List.replicate n false := by
  unfold zeros
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [expand,List.replicate_succ,List.flatten_cons,List.cons_append,List.nil_append]
    exact congrArg (false :: ·) ih

end Word
end Rule30.Succinct
