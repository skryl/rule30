import Rule30.ComplexityRouteProduct

/-!
Share one of four calls in the deterministic path product. Only one
midpoint can be active, so the first permutation can be moved before
the whole list. Its condition is that the first half has an endpoint.
This does not require a promise that the graph is total.
-/
namespace Rule30.Complexity.Uniform.Route.Shared
open Actions (Cell)
open ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel.Field.Pair.Prime
open Positive
set_option maxHeartbeats 2800000
set_option Elab.async false

variable {α : Type} {n : Nat}

def test (z a : Option (Fin n)) : Bool :=
  match z with
  | none => a.isSome
  | some y => decide (a=some y)

def triple (m : Drive) (b c : Bool) (i : Cell) : Cell :=
  let e := code m
  flip e.d c (flip e.c b (flip e.b c i))

theorem inactive (m : Drive) (c : Bool) (i : Cell) : triple m false c i=i :=
  mul m false c i

theorem active (m : Drive) (c : Bool) (i : Cell) :
    triple m true c (flip (code m).a true i)=flip m c i := by
  have e := mul m true c i
  rw [Bool.true_and] at e
  exact e

variable (v : α → Bool) (p : Fin n → Plan α)

theorem shared (m : Drive) (a : Option (Fin n)) (f : Fin n → Option (Fin n))
    (z : Option (Fin n))
    (h : ∀y i,execute v (p y) i=triple m (decide (a=some y)) (test z (f y)) i)
    (i : Cell) :
    execute v ((List.finRange n).flatMap p) (flip (code m).a a.isSome i)=
      flip m (test z (a.bind f)) i := by
  cases a with
  | none =>
    rw [skip v p _ _ (fun y _ j => by rw [h];exact inactive _ _ _)]
    cases z <;> rfl
  | some b =>
    rw [one v p b _ (nodup _) (member b) _,h,decide_eq_true rfl]
    exact active m _ _
    intro y n j
    rw [h,decide_eq_false (by simpa using Ne.symm n : some b≠some y)]
    exact inactive _ _ _

theorem existsAt (m : Drive) (a : Option (Fin n))
    (h : ∀y i,execute v (p y) i=flip m (decide (a=some y)) i)
    (i : Cell) :
    execute v ((List.finRange n).flatMap p) i=flip m a.isSome i := by
  cases a with
  | none => exact skip v p _ _ (fun y _ j => by rw [h];rfl)
  | some b =>
    rw [one v p b _ (nodup _) (member b) _,h,decide_eq_true rfl]
    rfl
    intro y n j
    rw [h,decide_eq_false (by simpa using Ne.symm n : some b≠some y)]
    rfl

end Rule30.Complexity.Uniform.Route.Shared
