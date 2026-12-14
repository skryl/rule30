import Rule30.WatchDeadline

/-!
Finite certificates for the two inequalities. Read addresses low bit
first. An internal node stores an upper bound on the values below it.
Only terminal values define the rank. The checks on the stored bounds
are separate from the checks on the Rule 30 transitions.
-/
namespace Rule30.Watched.Control.Edge.Descent

inductive Tree where
  | leaf (r : Nat)
  | fork (cap : Nat) (zero one : Tree)

namespace Tree
noncomputable section

def ceiling : Tree → Nat
  | .leaf r | .fork r _ _ => r

def left : Tree → Tree
  | .leaf r => .leaf r
  | .fork _ a _ => a

def right : Tree → Tree
  | .leaf r => .leaf r
  | .fork _ _ b => b

def child (t : Tree) (b : Bool) : Tree := if b then t.right else t.left

def rank : Tree → Nat → Nat
  | .leaf r, _ => r
  | .fork _ a b, x => if x.testBit 0 then b.rank (x >>> 1) else a.rank (x >>> 1)

/-- A short subtree can be supplied as a single integer. A leaf
has one byte, a fork has a tag byte and a left-subtree byte count.
A malformed input still denotes a tree and must pass all checks. -/
def read : Nat → Nat → Tree :=
  Nat.rec (motive:=fun _ => Nat → Tree) (fun v => leaf (v%128)) fun _ go v =>
    if Nat.ble (v%256) 127 then leaf (v%128)
    else fork (v%128) (go (v >>> 16)) (go (v >>> (16+8*((v >>> 8)%256))))

def seek (t : Tree) : Nat → Nat → Tree
  | 0, _ => t
  | d+1, x => (t.child (x.testBit 0)).seek d (x >>> 1)

def bounded : Tree → Nat → Bool
  | .leaf r, n => decide (r≤n)
  | .fork r a b, n => decide (r≤n) && a.bounded r && b.bounded r

/-- Output bit four for all 512 nine-site inputs, low address first.
Its equality with the four-step Rule 30 transition is checked below. -/
def mask : Nat :=
  0x69a55a99a5a56996a5a55aaa5a69aa6969a55a99a5a56996a5a55aaa5a69aa6969a55a99a5a56996a5a55aaa5a69aa69a5a55aaaa5a56996a5a55aaa5aa5aaaa

def stencil (v : Nat) := mask.testBit (v%512)

def accepts (pace : Bool) (charge r s : Nat) : Bool :=
  Nat.ble (s+charge) r || (pace && s == 0)

def enough (pace : Bool) (charge : Nat) (s t : Tree) :=
  match s with
  | .leaf r => accepts pace charge r t.ceiling
  | .fork .. => false

def verify (pace : Bool) (charge : Nat) : Nat → Tree → Tree → Nat → Bool :=
  Nat.rec (motive:=fun _ => Tree → Tree → Nat → Bool)
    (fun s t _ => enough pace charge s t) fun _ go s t v =>
      enough pace charge s t ||
        (go s.left (t.child (stencil v)) (v >>> 1) &&
         go s.right (t.child (stencil (v+256))) ((v+256) >>> 1))

def portion (pace : Bool) (t : Tree) (d x : Nat) :=
  let s := t.seek (d+8) x
  if x.testBit 0 then
    if pace then
      match s with
      | .leaf r => decide (0<r)
      | .fork .. => false
    else verify false 1 70 s (t.seek (d+11) (pass (block x))) (x >>> d)
  else verify pace (if pace then fee x else 0) 70 s (t.seek (d+4) (pass x)) (x >>> d)

end
end Tree
end Rule30.Watched.Control.Edge.Descent
