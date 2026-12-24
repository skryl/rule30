import Rule30.Basic

/-! The five binary cells immediately after a tap's readout.
A second copy displaced by one half-period receives the opposite bit. -/
namespace Rule30.WriteChain.Quartet
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

abbrev Cell := Fin 32
abbrev Op := Fin 4
abbrev State := Cell × Cell

def command (s : Cell) : Op := ⟨s.val / 8, by omega⟩

def move (s : Cell) (q : Bool) : Cell :=
  let y := (!q).toNat
  let a := 4*s.val+2*y+1
  let b := (2*s.val+y) ||| s.val
  ⟨(a ^^^ b)%32,Nat.mod_lt _ (by decide)⟩

def nextPair (s : State) (q : Bool) : State := (move s.1 q,move s.2 (!q))
def missing (p : Op) (s : State) := command s.1≠p ∧ command s.2≠p
instance (p : Op) (s : State) : Decidable (missing p s) := by unfold missing;infer_instance

def key (s : State) := 32*s.1.val+s.2.val

/-- Nibbles in the first table bound how far left and right a
missing-command path extends, capped at nine on both sides.
The second table overapproximates endpoints at each distance mod six. -/
structure Table where
  bound : Nat
  ends : Nat → Nat

namespace Table
variable (g : Table)

def left (s : State) := (g.bound >>> (8*key s)) % 16
def right (s : State) := (g.bound >>> (8*key s+4)) % 16
def core (s : State) := 9≤g.left s ∧ 9≤g.right s
instance (s : State) : Decidable (g.core s) := by unfold core;infer_instance

def row (s : State) (i : Nat) := (g.ends (key s) >>> (32*i)) % 2^32
def allows (s : State) (i : Nat) (x : Cell) := (g.row s i).testBit x.val

def Check (p : Op) (s : State) (q : Bool) : Prop :=
  let u := nextPair s q
  (missing p s → min 9 (g.right u+1) ≤ g.right s) ∧
  (missing p u → min 9 (g.left s+1) ≤ g.left u) ∧
  (g.core s →
    g.allows s 0 s.1=true ∧
    g.allows s 2 s.2=false ∧ g.allows s 4 s.2=false ∧
    (g.core u → ∀j : Fin 6,(g.row u j.val &&& g.row s ((j.val+1)%6))=g.row u j.val))

instance (p : Op) (s : State) (q : Bool) : Decidable (g.Check p s q) := by
  unfold Check
  infer_instance

def Valid (p : Op) := ∀a b : Cell,∀q : Bool,g.Check p (a,b) q
end Table

end Rule30.WriteChain.Quartet
