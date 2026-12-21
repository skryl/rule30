import Rule30.ComplexityParityWalk

/-! A local address into a sum or product. Index a single midpoint,
then select just one of the six calls within its product. -/
namespace Rule30.Complexity.Uniform.Parity
open Actions (Cell)
open ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel.Field.Pair.Prime
open Positive
set_option maxHeartbeats 6000000
set_option maxRecDepth 9500
set_option Elab.async false
variable {α : Type} {n d : Nat}

namespace Program

theorem choose {β : Type} (f : β → Program α) (s : ∀i,(f i).length=d)
    (l : List β) (m : Swap) (j i : Nat) (h : j<l.length) (u : i<d) :
    ((sum f l).pins m)[j*d+i]?=((f l[j]).pins m)[i]? := by
  induction l generalizing j with
  | nil => contradiction
  | cons a l ih =>
    rw [sum]
    change ((f a).pins m++(sum f l).pins m)[j*d+i]?=_
    cases j with
    | zero =>
      rw [Nat.zero_mul,Nat.zero_add,List.getElem?_append_left (by rw [size,s];exact u)]
      rfl
    | succ j =>
      rw [Nat.succ_mul,List.getElem?_append_right (by rw [size,s];omega),size,s,
        show j*d+d+i-d=j*d+i by omega,ih j (by simpa using h)]
      rfl

theorem lookup (f : Fin n → Program α) (s : ∀i,(f i).length=d) (m : Swap) (j i : Nat)
    (h : j<n) (u : i<d) :
    ((sum f (List.finRange n)).pins m)[j*d+i]?=((f ⟨j,h⟩).pins m)[i]? := by
  rw [choose f s _ m j i (by simpa using h) u,List.getElem_finRange]
  rfl

def selectSix (p q : Program α) (m : Swap) (j i : Nat) : Option (Pin α) :=
  let a := code m
  match j with
  | 0 => (p.pins a.a)[i]?
  | 1 => (q.pins a.b)[i]?
  | 2 => (p.pins a.c)[i]?
  | 3 => (q.pins a.d)[i]?
  | 4 => (p.pins a.e)[i]?
  | _ => (q.pins a.f)[i]?

theorem six (p q : Program α) (h : p.length=d) (u : q.length=d)
    (m : Swap) (j i : Nat) (l : j<6) (g : i<d) :
    ((p.times q).pins m)[j*d+i]?=selectSix p q m j i := by
  simp only [times]
  rcases j with (_|_|_|_|_|_|j)
  all_goals try omega
  all_goals
    dsimp only [selectSix]
    repeat' first
      | rw [List.getElem?_append_left (by simp only [List.length_append,size,h,u];omega)]
      | rw [List.getElem?_append_right (by simp only [List.length_append,size,h,u];omega)]
    try simp only [List.length_append,size,h,u]
    congr 1 <;> omega

end Program
end Rule30.Complexity.Uniform.Parity
