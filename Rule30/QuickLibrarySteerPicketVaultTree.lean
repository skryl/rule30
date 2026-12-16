import Rule30.QuickLibrarySteerPicketAlarm
import Lean.Elab.Term

namespace Rule30.Quick.Seven.Library.Steer.Picket.Vault
open Packet Plan.Packed
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option exponentiation.threshold 2048
set_option maxRecDepth 12000

/-! Bounded ranks at a Picket receiver. Zero certifies permanent
silence, one denotes a low at the current visit. A live high visit
off the ten-site stock has odd rank at least three. Branches are
annotated with a checked upper bound on both subtrees. -/

inductive Tree where
  | leaf (n : Nat)
  | node (n : Nat) (a b : Tree)

open Tree

def decode : Nat → Nat → Tree
  | 0,q => leaf q
  | n+1,q =>
    if q<1024 then leaf q else
    let z := (q-1024) >>> 10
    let w := z%65536
    node (q%1024) (decode n ((z >>> 16)%2^w)) (decode n (z >>> (16+w)))

/- This elaborator supplies only the tree data. The certificates
are checked independently for the literal trees it constructs. -/
private def literal : Tree → Lean.Expr
  | leaf n => Lean.mkApp (Lean.mkConst ``Tree.leaf) (Lean.mkRawNatLit n)
  | node n a b => Lean.mkApp3 (Lean.mkConst ``Tree.node) (Lean.mkRawNatLit n)
      (literal a) (literal b)

elab "rankTree%" z:num : term => do
  return literal (decode 55 z.getNat)

def cap : Tree → Nat
  | leaf n => n
  | node n _ _ => n

def valid : Tree → Bool
  | leaf _ => true
  | node n a b => decide (cap a≤n ∧ cap b≤n) && valid a && valid b

def next : Tree → Bool → Tree
  | leaf n,_ => leaf n
  | node _ a b,c => if c then b else a

def follow : Nat → Tree → Nat → Tree
  | 0,s,_ => s
  | n+1,s,z => follow n (next s (z.testBit 0)) (z >>> 1)

def Mark (z n : Nat) : Prop :=
  if z%8=5 then n≤267 ∧ n≠1 ∧ (z=0x2fd ∨ n=0 ∨ n%2=1)
  else n=1

instance (z n : Nat) : Decidable (Mark z n) := by
  unfold Mark
  infer_instance

def shape (z : Nat) : Tree → Bool
  | leaf n => decide (Mark z n)
  | node _ a b => shape z a && shape z b

def cost (first : Bool) (n : Nat) := if first then n%2 else 0

def check (first : Bool) : Tree → Tree → Bool → Bool → Bool
  | leaf n,s,l,c =>
    if first=true ∧ n=1 then true
    else decide (cap (if c then next s (!l) else s) < n+1-cost first n)
  | node _ a b,s,l,c =>
    check first a (next s (localRule l c false)) c false &&
    check first b (next s (localRule l c true)) c true

def holds (r s : Tree) (first : Bool) :=
  valid s && check first (next r false) s first false &&
    check first (next r true) s first true

end Rule30.Quick.Seven.Library.Steer.Picket.Vault
