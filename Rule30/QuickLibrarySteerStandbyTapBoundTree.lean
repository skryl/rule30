import Rule30.QuickLibrarySteerStandbyTapSeed

namespace Rule30.Quick.Seven.Library.Steer.Standby.Tap.Bound
open Packet Plan.Packed
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option exponentiation.threshold 2048
set_option maxRecDepth 12000

/-! A decreasing certificate for a quiet sequence of visits
avoiding the permanently quiet ten-bit cylinder. A branch reads
successively higher sites. The leaves give a time budget.
A leaf labelled 1023 is outside the reachable subset. -/

inductive Tree where
  | leaf (n : Nat)
  | node (a b : Tree)

open Tree

def decode : Nat → Nat → Tree
  | 0,q => leaf q
  | n+1,q =>
    if q<1024 then leaf q else
    let z := q-1024
    let w := z%65536
    node (decode n ((z >>> 16)%2^w)) (decode n (z >>> (16+w)))

def next : Tree → Bool → Tree
  | leaf n,_ => leaf n
  | node a b,c => if c then b else a

def positive : Tree → Bool
  | leaf n => decide (0<n)
  | node a b => positive a && positive b

def below (n : Nat) : Tree → Bool
  | leaf m => decide (m<n)
  | node a b => below n a && below n b

def follow : Nat → Tree → Nat → Tree
  | 0,s,_ => s
  | n+1,s,z => follow n (next s (z.testBit 0)) (z >>> 1)

def initial (s : Tree) (z : Nat) :=
  let a := follow 10 s z
  decide (z%8≠5 ∨ z=0x3ad) || (positive a && below 595 a)

def edge : Tree → Tree → Bool → Bool → Bool
  | leaf n,s,l,c =>
    if n=0 ∨ n=1023 then true else below n (if c then next s (!l) else s)
  | node a b,s,l,c =>
    edge a (next s (localRule l c false)) c false &&
    edge b (next s (localRule l c true)) c true

def drops (r s : Tree) (d : Bool) :=
  edge (next r false) s d false && edge (next r true) s d true

end Rule30.Quick.Seven.Library.Steer.Standby.Tap.Bound
