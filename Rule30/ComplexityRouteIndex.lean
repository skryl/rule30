import Rule30.ComplexityRouteProduct

/-! Direct indexing of a candidate midpoint and one of four subcalls. -/
namespace Rule30.Complexity.Uniform.Route
open Actions (Cell)
open ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel.Field.Pair.Prime
open Positive
set_option maxHeartbeats 6000000
set_option maxRecDepth 9500
set_option Elab.async false
variable {α : Type} {n d : Nat}

theorem part {β : Type} (f : β → List α) (s : ∀i,(f i).length=d)
    (l : List β) (j i : Nat) (h : j<l.length) (u : i<d) :
    (l.flatMap f)[j*d+i]?=(f l[j])[i]? := by
  induction l generalizing j with
  | nil => contradiction
  | cons a l ih =>
    rw [List.flatMap_cons]
    cases j with
    | zero =>
      rw [Nat.zero_mul,Nat.zero_add,List.getElem?_append_left (by rw [s];exact u)]
      rfl
    | succ j =>
      rw [Nat.succ_mul,List.getElem?_append_right (by rw [s];omega),s,
        show j*d+d+i-d=j*d+i by omega,ih j (by simpa using h)]
      rfl

theorem lookup (f : Fin n → List α) (s : ∀i,(f i).length=d) (j i : Nat)
    (h : j<n) (u : i<d) :
    ((List.finRange n).flatMap f)[j*d+i]?=(f ⟨j,h⟩)[i]? := by
  rw [part f s _ j i (by simpa using h) u,List.getElem_finRange]
  rfl

def selectFour (p q : Drive → Plan α) (m : Drive) (j i : Nat) : Option (Pin α) :=
  let a := code m
  match j with
  | 0 => (p a.a)[i]?
  | 1 => (q a.b)[i]?
  | 2 => (p a.c)[i]?
  | _ => (q a.d)[i]?

theorem four (p q : Drive → Plan α) (h : ∀m,(p m).length=d) (u : ∀m,(q m).length=d)
    (m : Drive) (j i : Nat) (l : j<4) (g : i<d) :
    (meet p q m)[j*d+i]?=selectFour p q m j i := by
  unfold meet
  rcases j with (_|_|_|_|j)
  all_goals try omega
  all_goals
    dsimp only [selectFour]
    repeat' first
      | rw [List.getElem?_append_left (by simp only [List.length_append,h,u];omega)]
      | rw [List.getElem?_append_right (by simp only [List.length_append,h,u];omega)]
    try simp only [List.length_append,h,u]
    congr 1 <;> omega

end Rule30.Complexity.Uniform.Route
