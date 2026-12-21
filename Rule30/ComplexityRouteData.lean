import Rule30.ComplexityRegular

/-!
On a deterministic path only one midpoint can contribute. This
lets us use five-cycles and concatenate the candidate programs.
A commutator uses four child visits for the product. The six cycles
can all be selected using ten commands with four unsigned pins.
-/
namespace Rule30.Complexity.Uniform.Route
open Actions (Cell)
open ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel.Field.Pair.Prime
open Positive
set_option maxHeartbeats 6000000
set_option maxRecDepth 9500
set_option Elab.async false
variable {α : Type} {n d : Nat}

abbrev Drive := Fin 6
structure RowCode where
  bits : Nat
  action : Nat
  a : Drive
  b : Drive
  c : Drive
  d : Drive
  deriving Inhabited

def entries : Array RowCode := #[
  ⟨0x8a80,0x3062,4,3,2,1⟩,
  ⟨0xa0808,0x2819,0,2,5,4⟩,
  ⟨0xa2020,0x20e1,5,1,0,3⟩,
  ⟨0x22a00,0x3302,2,0,4,5⟩,
  ⟨0x22202,0x1503,1,5,3,0⟩,
  ⟨0x88808,0x1813,3,4,1,2⟩
]

def code (m : Drive) := entries[m.val]!
def flip (m : Drive) (x : Bool) (i : Cell) : Cell :=
  if x then ⟨(((code m).action >>> (3*i.val)) % 8) % 5,Nat.mod_lt _ (by decide)⟩ else i

def put (m : Drive) (p : Pin α) (j : Nat) : Pin α :=
  match ((code m).bits >>> (2*j)) % 4 with
  | 0 => .z
  | 1 => .o
  | _ => p

def bit (m : Drive) (x : Bool) (j : Nat) : Bool :=
  match ((code m).bits >>> (2*j)) % 4 with
  | 0 => false
  | 1 => true
  | _ => x

theorem mul (m : Drive) (x y : Bool) (i : Cell) :
    let p := code m
    flip p.d y (flip p.c x (flip p.b y (flip p.a x i))) =
      flip m (x && y) i := by
  decide +revert +kernel

theorem top (x : Bool) :
    decide (Finger.result [false] (flip 0 x 2)=2)=x := by
  cases x <;> decide +kernel

theorem exactBits (m : Drive) (x : Bool) (i : Cell) :
    Finger.result ((List.range 10).map (bit m x)) i = flip m x i := by
  decide +revert +kernel

theorem run (m : Drive) (v : α → Bool) (p : Pin α) (i : Cell) :
    execute v ((List.range 10).map (put m p)) i = flip m (load v p) i := by
  have h : load v ∘ put m p=bit m (load v p) := by
    funext j
    simp only [Function.comp_apply,put,bit]
    generalize (((code m).bits >>> (2*j)) % 4) = k
    rcases k with (_|_|k) <;> rfl
  rw [execute,List.map_map,h,exactBits]

end Rule30.Complexity.Uniform.Route
