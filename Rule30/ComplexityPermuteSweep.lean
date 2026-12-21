import Rule30.ComplexityPermuteSum

/-! The end of one conjugation and the start of its neighbor use
one left-half query, with opposite signs on the two destinations.
The right halves contribute the whole sweep and a single extra
action at the actual midpoint. -/
namespace Rule30.Complexity.Uniform.Route.Permute
open Actions (Cell)
open ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel.Field.Pair.Prime
open Positive
set_option maxHeartbeats 5000000
set_option Elab.async false
variable {α : Type} {n : Nat}
abbrev Left (α : Type) (n : Nat) := End n → End n → Plan α
abbrev Right (α : Type) (n : Nat) := Fin n → Plan α

def body (l : Left α n) (r : Right α n) : End n → List (Fin n) → Plan α
  | prev,[] => l none prev
  | prev,y::ys => l (some y) prev ++ r y ++ body l r (some y) ys

def flag (b : Bool) : Pin α := if b then .o else .z
theorem flagValue (v : α → Bool) (b : Bool) : load v (flag b)=b := by cases b <;> rfl

variable (m : Mode) (h : Hue) (p q : End n) (u : Fin n) (f : Fin n → Fin n)
  (v : α → Bool) (l : Left α n) (r : Right α n)
  (hl : ∀a b i,execute v (l a b) i=effect (next m) (spin m) a b u i)
  (hr : ∀y i,execute v (r y) i=effect m (prep m h) p q (f y) i)

def combine (m : Mode) (h : Hue) (p q : End n) (l : Left α n) (r : Right α n) : Plan α :=
  body l r none (List.finRange n) ++ word m (prep m h) (flag q.isSome) (flag p.isSome)

theorem step (y : Fin n) (a : Bool) (i : Cell) :
    pop m a (effect m (prep m h) p q (f y) (push m a i)) =
      effect m (prep m h) p q (f y) (if a then effect m h p q (f y) i else i) :=
  conjugate m h a _ _ i

include hl hr in
theorem scan (prev : End n) (ys : List (Fin n)) (nd : ys.Nodup) (i : Cell) :
    execute v (body l r prev ys) i =
      let j := pop m (hit prev u) i
      sweep m (prep m h) f p q ys (if u∈ys then effect m h p q (f u) j else j) := by
  induction ys generalizing prev i with
  | nil =>
    rw [body,hl]
    simp only [List.not_mem_nil,if_false,sweep,sum]
    simp [effect,pair,hit,pop,turn]
  | cons y ys ih =>
    rw [List.nodup_cons] at nd
    rw [body,join,join,hl,hr,ih _ nd.2]
    change sweep m (prep m h) f p q ys
        (if u∈ys then effect m h p q (f u) _ else _) =
      sweep m (prep m h) f p q (y::ys) _
    have e : effect (next m) (spin m) (some y) prev u i =
        push m (hit (some y) u) (pop m (hit prev u) i) := rfl
    rw [e,step,start]
    by_cases b : u=y
    · subst y
      simp [hit,nd.1]
    · simp only [List.mem_cons,b,false_or,show hit (some y) u=false by simp [hit,b],if_false,
        Bool.false_eq_true]
      split
      · rw [exchange]
      · rfl

include hl hr in
theorem product (b : Bij f) (i : Cell) :
    execute v (combine m h p q l r) i=effect m h p q (f u) i := by
  rw [combine,join,scan m h p q u f v l r hl hr _ _ (nodup n),run,flagValue,flagValue]
  simp only [member u,if_true]
  rw [remove _ _ _ _ _ b]
  simp [pop,hit,turn]

end Rule30.Complexity.Uniform.Route.Permute
