import Rule30.TransitAdmissible

/-!
Every Boolean function on n+1 inputs is a sum of products of two
admissible functions, one at n and the other at n+1. The proof
peels off the last bit and exchanges the roles of the two factors.
-/
namespace Rule30.Controlled.Exact
open Arithmetic

def basePart (i : Nat) (f : Test) := plus f (times (bit i) (delta i f))

theorem coefficient {i : Nat} {f : Test} (h : Small i f) :
    delta i (times (bit i) f) = f := by
  funext x
  rw [delta,times,times,small_same h (by omega)]
  simp only [bit,Transit.Integrals.flip,if_pos rfl]
  cases x i <;> cases f x <;> rfl

theorem basePart_small {i : Nat} {f : Test} (h : Small (i+1) f) :
    Small i (basePart i f) :=
  lower h ((bit_small (by omega)).both ((small_delta h).mono (by omega)))
    (coefficient (small_delta h)).symm

structure Basis (n : Nat) (V : Test → Type) where
  cast : ∀ {f g}, V f → (∀ x, f x = g x) → V g
  add : ∀ {f g}, V f → V g → V (plus f g)
  pair : ∀ f g, Admissible n f → Admissible (n+1) g → V (times f g)

variable {n : Nat} {V : Test → Type}

def Basis.lower (a : Basis (n+1) V) : Basis n V where
  cast := a.cast
  add := a.add
  pair f g hf hg :=
    a.cast (a.pair g f hg (no_last (hf.small.mono (by omega))))
      (fun x => Bool.and_comm _ _)

def Basis.upper (a : Basis (n+1) V) :
    Basis n (fun f => V (times (bit (n+1)) f)) where
  cast u e := a.cast u (fun x => by simp [times,e])
  add p q := a.cast (a.add p q) (fun x =>
    (show ∀ a b c : Bool, ((a && b) ^^ (a && c)) = (a && (b ^^ c)) by decide) _ _ _)
  pair f g hf hg := a.cast (a.pair g _ hg hf.top)
    (fun x => (show ∀ a b c : Bool, (a && (b && c)) = (b && (c && a)) by decide) _ _ _)

def span : (n : Nat) → (V : Test → Type) → Basis n V →
    (f : Test) → Small (n+1) f → V f
  | 0, _, a, f, h => a.cast (a.pair unit f unit_small h) (fun _ => by simp [times,unit])
  | n+1, _, a, f, h =>
    let lo := span n _ a.lower (basePart (n+1) f) (basePart_small h)
    let hi := span n _ a.upper (delta (n+1) f) (small_delta h)
    a.cast (a.add lo hi) (fun x => by simp [basePart,plus,Bool.xor_assoc])

end Rule30.Controlled.Exact
