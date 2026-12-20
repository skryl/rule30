import Rule30.GridRevisitPhaseXorOrbit

/-!
Four live pulse positions. The register holds one phase bit
and one delay bit. Three sections increment the joint state mod 4.
A separate section tests for state one on the same input edge.
-/
namespace Rule30.Grid.Revisit.PhaseCounter.Wheel
open HiddenFollow.Phase
open TagRelay.Sixteen
open Plan.Packed (join)

inductive Lane
  | a | b | c
  deriving DecidableEq

inductive Part
  | first | second | third | probe | carry | merge
  deriving DecidableEq

def Lane.phase : Lane → Nat
  | .a => 30
  | .b => 4
  | .c => 18

def Lane.state : Lane → Fin 4 → State
  | .a, 0 | .a, 2 | .b, 2 | .c, 1 | .c, 3 => .high
  | .a, 1 | .a, 3 | .b, 0 => .base
  | _, _ => .low

def Lane.offset : Lane → Fin 4 → Nat
  | _, 0 => 0
  | .a, 1 => 8
  | .a, 2 => 34
  | .a, 3 => 42
  | .b, 1 => 14
  | .b, 2 => 26
  | .b, 3 => 48
  | .c, 1 => 12
  | .c, 2 => 34
  | .c, 3 => 46

def Part.src : Part → Lane
  | .first | .probe => .a
  | .second | .carry | .merge => .b
  | .third => .c

def Part.dst : Part → Lane
  | .first | .probe => .b
  | .second | .carry | .merge => .c
  | .third => .a

def Part.cost : Part → Nat
  | .first | .probe => 879
  | .second | .carry | .merge => 885
  | .third => 883

def Part.send : Part → Fin 4 → Fin 4
  | .first, 0 => 0
  | .first, 1 => 2
  | .first, 2 => 3
  | .first, 3 => 1
  | .second, 0 => 1
  | .second, 1 => 0
  | .second, i => i
  | .third, i => i
  | .carry, i => i
  | .merge, 3 => 2
  | .merge, i => i
  | .probe, 1 => 0
  | .probe, _ => 2

def layer (a : Part) (q : Nat) : Nat → Nat
  | 0 => q
  | t+1 => HiddenTile.tick (2^1194*HiddenFollow.Phase.pair (a.src.phase+t)+layer a q t)%2^1194

def steady (a : Part) (q : Nat) : Nat → Bool
  | 0 => true
  | t+1 =>
    let p := a.src.phase+t
    let w := layer a q t
    steady a q t && decide (w<2^1194 ∧ eff w=HiddenFollow.Phase.pair (a.src.phase+13+t) ∧
      ∀ s : Fin 4,eff s.val=HiddenFollow.Phase.pair p →
        HiddenTile.tick (2^1194*s.val+w)%2^1194=layer a q (t+1))

def flight (a : Part) (i : Fin 4) := a.cost+a.dst.offset (a.send i)-a.src.offset i
def seed (a : Part) (i : Fin 4) (q : Nat) :=
  join 1 1194 (layer a q (a.src.offset i)) (a.src.state i).code

def check (a : Part) (i : Fin 4) (q cert : Nat) :=
  let n := a.src.offset i
  let s := a.dst.state (a.send i)
  let u := seed a i q
  steady a q n && clear (flight a i) (a.src.phase+13+n) u &&
    Ending.check s.width s.code (flight a i) (1194+(a.src.state i).width) u
      0xffffffffffffffff cert

theorem bounds (a : Part) : ∀ i,
    a.src.offset i+flight a i=a.cost+a.dst.offset (a.send i) ∧
    (a.src.phase+13+a.cost)%34=a.dst.phase%34 ∧
    (a.dst.phase+a.dst.offset (a.send i))%34=(a.dst.state (a.send i)).phase%34 := by
  cases a <;> decide +kernel

end Rule30.Grid.Revisit.PhaseCounter.Wheel
