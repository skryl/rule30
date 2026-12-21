import Rule30.ComplexityRegular

/-!
Parity admits a particularly simple addition law. Use an involution
to represent true. Two identical actions in a row cancel. There are
fifteen ways to exchange two disjoint pairs among five objects. Six
calls to subprograms suffice for multiplication of two Boolean values.
-/
namespace Rule30.Complexity.Uniform.Parity
open Actions (Cell)
open ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel.Field.Pair.Prime
open Positive
set_option maxHeartbeats 6000000
set_option maxRecDepth 9500
set_option Elab.async false
variable {α : Type} {n d : Nat}

abbrev Swap := Fin 15
structure RowCode where
  bits : Nat
  action : Nat
  a : Swap
  b : Swap
  c : Swap
  d : Swap
  e : Swap
  f : Swap
  deriving Inhabited

def entries : Array RowCode := #[
  ⟨0x08800, 0x3850, 13,9,8,12,5,6⟩,
  ⟨0x62100, 0x2318, 14,6,11,12,3,9⟩,
  ⟨0x01824, 0x14e0, 12,3,9,14,6,11⟩,
  ⟨0x20800, 0x3881, 6,10,12,7,9,4⟩,
  ⟨0x21804, 0x44c1, 12,8,9,13,6,5⟩,
  ⟨0x22000, 0x2701, 9,7,12,10,6,4⟩,
  ⟨0x18840, 0x380a, 8,1,13,2,5,0⟩,
  ⟨0x18240, 0x421a, 14,5,11,13,3,8⟩,
  ⟨0x06090, 0x1622, 11,4,14,10,3,7⟩,
  ⟨0x82000, 0x210b, 11,0,14,2,3,1⟩,
  ⟨0x88000, 0x4053, 13,3,8,14,5,11⟩,
  ⟨0x86010, 0x10a3, 10,5,7,13,4,8⟩,
  ⟨0x00609, 0x04cc, 14,0,11,1,3,2⟩,
  ⟨0x48900, 0x0654, 14,4,11,7,3,10⟩,
  ⟨0x60900, 0x029c, 13,4,8,10,5,7⟩
]

def code (m : Swap) := entries[m.val]!
def flip (m : Swap) (x : Bool) (i : Cell) : Cell :=
  if x then ⟨(((code m).action >>> (3*i.val)) % 8) % 5,Nat.mod_lt _ (by decide)⟩ else i

def put (m : Swap) (p : Pin α) (j : Nat) : Pin α :=
  match ((code m).bits >>> (2*j)) % 4 with
  | 0 => .z
  | 1 => .o
  | _ => p

def bit (m : Swap) (x : Bool) (j : Nat) : Bool :=
  match ((code m).bits >>> (2*j)) % 4 with
  | 0 => false
  | 1 => true
  | _ => x

theorem add (m : Swap) (x y : Bool) (i : Cell) :
    flip m y (flip m x i)=flip m (x ^^ y) i := by
  decide +revert +kernel

theorem mul (m : Swap) (x y : Bool) (i : Cell) :
    let p := code m
    flip p.f y (flip p.e x (flip p.d y (flip p.c x (flip p.b y (flip p.a x i))))) =
      flip m (x && y) i := by
  decide +revert +kernel

theorem top (x : Bool) :
    decide (Finger.result [false] (flip 0 x 2)=2)=x := by
  cases x <;> decide +kernel

theorem exactBits (m : Swap) (x : Bool) (i : Cell) :
    Finger.result ((List.range 10).map (bit m x)) i = flip m x i := by
  decide +revert +kernel

theorem run (m : Swap) (v : α → Bool) (p : Pin α) (i : Cell) :
    execute v ((List.range 10).map (put m p)) i = flip m (load v p) i := by
  have h : load v ∘ put m p=bit m (load v p) := by
    funext j
    simp only [Function.comp_apply,put,bit]
    generalize (((code m).bits >>> (2*j)) % 4) = k
    rcases k with (_|_|k) <;> rfl
  rw [execute,List.map_map,h,exactBits]

end Rule30.Complexity.Uniform.Parity
