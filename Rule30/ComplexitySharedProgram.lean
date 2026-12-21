import Rule30.ComplexitySharedProbe

/-! The flag full is used only when every row of every layer is total.
With that promise the shared existence probe is just one fixed word.
Without it, compile the probe recursively from the same positive pins.
-/
namespace Rule30.Complexity.Uniform.Route.Shared
open Actions (Cell)
open ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel.Field.Pair.Prime
open Positive
set_option maxHeartbeats 4200000
set_option Elab.async false

variable {α : Type} {n : Nat}

def word (m : Drive) (u : Pin α) : Plan α := (List.range 10).map (put m u)

def three (l r : Drive → Plan α) (m : Drive) : Plan α :=
  let e := code m
  r e.b ++ l e.c ++ r e.d

variable (a : Edges α n) (full : Bool)

def program : Nat → Nat → Fin n → Option (Fin n) → Drive → Plan α
  | 0,t,x,some z,m => word m (a t x z)
  | 0,t,x,none,m => (List.finRange n).flatMap fun y => word m (a t x y)
  | d+1,t,x,z,m =>
    (if full then word (code m).a .o else program d t x none (code m).a) ++
    (List.finRange n).flatMap (fun y =>
      three (program d t x (some y)) (program d (t+2^d) y z) m)

def script (d t : Nat) (x z : Fin n) : Plan α :=
  program a full d t x (some z) 0 ++ [.z]

def Valid (f : Next n) : Prop := full=true → ∀t x,(f t x).isSome=true

variable (v : α → Bool) (f : Next n)

theorem existsFull (h : Valid full f) (g : full=true) (d t : Nat) (x : Fin n) :
    (go f d t x).isSome=true := by
  induction d generalizing t x with
  | zero => exact h g t x
  | succ d ih =>
    rw [go]
    have v := ih t x
    cases e : go f d t x with
    | none => rw [e] at v;contradiction
    | some y => exact ih _ y

theorem result (h : Graph v a f) (g : Valid full f) (d t : Nat) (x : Fin n)
    (z : Option (Fin n)) (m : Drive) (i : Cell) :
    execute v (program a full d t x z m) i=flip m (test z (go f d t x)) i := by
  induction d generalizing t x z m i with
  | zero =>
    cases z with
    | some z => rw [program,word,run,h];rfl
    | none =>
      rw [program,go]
      apply existsAt
      intro y j
      rw [word,run,h]
  | succ d ih =>
    have front : execute v (if full then word (code m).a .o
        else program a full d t x none (code m).a) i =
        flip (code m).a (go f d t x).isSome i := by
      split
      next e => rw [word,run,existsFull full f g e];rfl
      next => exact ih _ _ _ _ _
    rw [program,join,front,go]
    apply shared
    intro y j
    simp only [three,join,ih]
    rfl

theorem finish (h : Graph v a f) (g : Valid full f) (d t : Nat) (x z : Fin n) :
    decide (execute v (script a full d t x z) 2=2)=decide (go f d t x=some z) := by
  rw [script,join,result a full v f h g]
  exact top _

end Rule30.Complexity.Uniform.Route.Shared
