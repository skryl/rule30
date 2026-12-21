import Rule30.ComplexityPermuteGate
import Rule30.ComplexityPermuteSupport

/-! Retain just the candidates that can be preimages of one of the
signed targets. If the actual midpoint is missing, its required
action is the identity. All cancellation arguments still apply. -/
namespace Rule30.Complexity.Uniform.Route.Permute.Link
open Actions (Cell)
open ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel.Field.Pair.Prime
open Positive
set_option maxHeartbeats 4000000
set_option Elab.async false
variable {α : Type} {n : Nat}

variable (m : Mode) (h : Hue) (p q : End n) (f : Fin n → Fin n) (ys : List (Fin n))

theorem onSet (b : Bij f) (nd : ys.Nodup) (e : ∀x,some (f x)=p → x∈ys) (i : Cell) :
    sum m h (hit p ∘ f) ys i=turn m h p.isSome i := by
  cases p with
  | none =>
    have z : hit (none : End n) ∘ f=hit none := by funext x;simp [hit]
    rw [z,unique _ _ _ _ nd]
    simp
  | some a =>
    obtain ⟨u,g⟩ := b a
    have z : hit (some a) ∘ f=hit (some u) := by funext x;simp [hit,g]
    have u' := e u (congrArg some ((g u).mpr rfl))
    rw [z,unique _ _ _ _ nd]
    simp [u']

def Contains := ∀x,some (f x)=p ∨ some (f x)=q → x∈ys

theorem off (e : Contains p q f ys) (x : Fin n) (l : x∉ys) (i : Cell) :
    effect m h p q (f x) i=i := by
  have g : ¬(some (f x)=p ∨ some (f x)=q) := fun h => l (e _ h)
  rw [not_or] at g
  simp [effect,hit,pair,turn,g.1,g.2]

theorem cancelOn (b : Bij f) (nd : ys.Nodup) (e : Contains p q f ys) (i : Cell) :
    pair m h q.isSome p.isSome (sweep m h f p q ys i)=i := by
  rw [sweep,onSet _ _ _ _ _ b nd (fun x z => e x (.inl z)),
    onSet _ _ _ _ _ b nd (fun x z => e x (.inr z))]
  unfold pair
  rw [undo,swap,undo]

def correction (m : Mode) (h : Hue) (p q : End n) : Plan α :=
  gate m (prep m h) (mark q.isSome p.isSome) 0 .z

def shortBody (l : Left α n) (r : Right α n) : Plan α :=
  body l r none ys ++ correction m h p q

theorem result (v : α → Bool) (u : Fin n) (l : Left α n) (r : Right α n)
    (hl : ∀a b i,execute v (l a b) i=effect (next m) (spin m) a b u i)
    (hr : ∀y i,execute v (r y) i=effect m (prep m h) p q (f y) i)
    (b : Bij f) (nd : ys.Nodup) (e : Contains p q f ys) (i : Cell) :
    execute v (shortBody m h p q ys l r) i=effect m h p q (f u) i := by
  rw [shortBody,join,correction,control,scan m h p q u f v l r hl hr _ _ nd]
  have j : load v (.z : Pin α)=false := rfl
  simp only [j,Bool.false_eq_true,if_false,normalize]
  rw [cancelOn _ _ _ _ _ _ b nd e]
  have zero : pop m (hit none u) i=i := by simp [pop,hit,turn]
  rw [zero]
  split
  · rfl
  next g => exact (off _ _ _ _ _ _ e _ g _).symm

end Rule30.Complexity.Uniform.Route.Permute.Link
