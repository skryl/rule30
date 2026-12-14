import Rule30.TransitInstruction
import Rule30.TransitSyncCheck

/-!
Evaluate a pair of consecutive five-tick instructions for all spatial
offsets of the synchronized strip in parallel. A right-moving ray visits
offset i at phase p only for a fixed residue i−2p modulo 32. Require
all 32 residues for every pair of instructions and every input.
-/
namespace Rule30.Transit.Instruction.Packed
open Sync (wall width)
open Plan.Packed (ones)

def rows (w : Nat) : Nat → Nat
  | 0 => w
  | n+1 =>
    let q := rows w n
    q ^^^ ((q >>> 1) ||| (q >>> 2))

structure Planes where
  a : Nat
  b : Nat
  c : Nat

def commands (w : Nat) : Nat → Planes
  | 0 => ⟨0,0,0⟩
  | n+1 =>
    let f := commands w n
    let y := rows w n >>> 2
    let z := rows w n >>> 3
    ⟨f.a ^^^ (y ||| z),f.b ^^^ (f.a ||| y),f.c ^^^ ((f.a ^^^ ones width) ||| y)⟩

def select (w : Nat) (b : Bool) := if b then w else w ^^^ ones width

def accept (p : Planes) (f : Op) :=
  select p.a f.a &&& select p.b f.b &&& select p.c f.c

def window (w : Nat) (v : Block) (f g : Op) :=
  ones (width-21) &&& select (w >>> 1) v.a &&& select w v.b &&&
    accept (commands w 5) f &&& accept (commands (rows w 5) 5) g

def diagonals (v : Block) (f g : Op) : Nat → Nat
  | 0 => 0
  | s+1 => diagonals v f g s ||| (window (wall s) v f g <<< (32-2*s))

def fold (w : Nat) : Nat → Nat
  | 0 => w &&& ones 32
  | k+1 => fold (w ||| (w >>> (32*2^k))) k

def seen (v : Block) (f g : Op) := fold (diagonals v f g 16) 8

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4000 in
theorem checked : ∀ a b l m n d e h : Bool,
    seen ⟨a,b⟩ ⟨l,m,n⟩ ⟨d,e,h⟩ = ones 32 := by decide +kernel

end Rule30.Transit.Instruction.Packed
