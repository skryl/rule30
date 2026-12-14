import Rule30.FetchCore

/-!
A finite certificate for reading, updating and selecting one pair.
The checked window includes the entire next pair and permits any
continuation to the right of the four-bit incoming state.
-/
namespace Rule30.Fetch.Cert
open Packet Plan.Packed Stride
open Forward.Cert (edit)

def block (f d : Pair) (s : Bool) :=
  join 1 458 (code f) (join 1 458 (code d) (state s))

def result (f : Pair) (s : Bool) := join 1 458 (code f) (state s)

def steps (n k : Nat) := List.replicate n true ++ List.replicate k false

def pass (s : Bool) := if s then
    parse "3131333333333133333331331331333133333313333333333313"
  else parse "13333333333331333133333331331333333333333331333333"

def cross (s b q : Bool) :=
  if !s && b && q then parse "13333131133" else parse "133333333"

def snap (f d : Pair) (s : Bool) (t : Nat) := evolve (block f d s) t
def middle (f d : Pair) (s q : Bool) := edit (snap f d s 138) 713 q
def inner (f d : Pair) (s q : Bool) := evolve (middle f d s q) 25
def near (f d : Pair) (s q e : Bool) := edit (inner f d s q) 674 e
def pair (f d : Pair) (s q e : Bool) := evolve (near f d s q e) 2
def panel (f d : Pair) (s q e x y : Bool) :=
  edit (edit (pair f d s q e) 645 x) 678 y

local instance (p : Pair → Prop) [∀ d, Decidable (p d)] :
    Decidable (∀ d, p d) :=
  decidable_of_iff (∀ a b : Bool, p (a,b))
    ⟨fun h d => h d.1 d.2, fun h a b => h (a,b)⟩

set_option maxRecDepth 30000
set_option maxHeartbeats 30000000
set_option exponentiation.threshold 1024

theorem times :
    elapsed (steps 42 2)=128 ∧ elapsed (steps 43 0)=129 ∧
    elapsed (steps 45 2)=137 ∧ elapsed (steps 49 0)=147 ∧
    (∀ s,elapsed (pass s)=138) ∧ (∀ s b q,elapsed (cross s b q)=25) := by
  decide +kernel

theorem before (d : Pair) (s : Bool) :
    let v := evolve (join 1 458 (code d) (state s)) 128
    checkSteps v 256 462 (join 1 458 (code d) (state s)) (steps 42 2)=true ∧
    v.testBit 187=(!d.1) ∧ v.testBit 255=(!d.2) := by decide +revert +kernel

theorem inputs (f d : Pair) (s : Bool) :
    checkSteps (snap f d s 129) 714 920 (block f d s) (steps 43 0)=true ∧
    (snap f d s 129).testBit 645=d.1 ∧
    (snap f d s 129).testBit 713=d.2 := by decide +revert +kernel

theorem fresh (f d : Pair) (s a b : Bool) :
    agree 714 (edit (edit (snap f d s 129) 645 a) 713 b) (snap f (a,b) s 129)=true := by
  decide +revert +kernel

theorem gate (d : Pair) (s : Bool) :
    let v := evolve (join 1 458 (code d) (state s)) 137
    checkSteps v 258 462 (join 1 458 (code d) (state s)) (steps 45 2)=true ∧
    v.testBit 255=d.2 ∧ v.testBit 256=s ∧ v.testBit 257=false := by
  decide +revert +kernel

theorem changed (f d : Pair) (s : Bool) :
    checkSteps (snap f d s 138) 724 920 (block f d s) (pass s)=true ∧
    (snap f d s 138).testBit 713=command s d.2 := by decide +revert +kernel

theorem steered (f d : Pair) (s q : Bool) :
    checkSteps (inner f d s q) 688 724 (middle f d s q) (cross s d.2 q)=true ∧
    (inner f d s q).testBit 674=select s d.2 q := by decide +revert +kernel

theorem written (f d : Pair) (s q e : Bool) :
    let v := evolve (near f d s q e) 1
    v.testBit 645=(!d.1) ∧ v.testBit 678=false ∧
    (pair f d s q e).testBit 645=d.1 ∧
    (pair f d s q e).testBit 678=copy s d.2 q := by decide +revert +kernel

end Rule30.Fetch.Cert
