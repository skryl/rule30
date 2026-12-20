import Rule30.GridRevisitVisitQuadLane

/-!
Each lane advances 768 physical ticks. Four consecutive groups of 128 lanes cover all command phases for fixed input B, C and D, starting with E low. Every adjacent-lane equality and the complete fourth-bit truth table are verified in the kernel.
-/
namespace Rule30.Grid.Revisit.Visit
open RingScan Carry
open ForwardLoom.Bobbin.Relay
open Rail Profile Fifteen Branch Pick Short Twin Growth
open Shadow.Control Counter
open TwentyThree.ArrayBit.Parallel Field Saturate
open TwentyThree.ArrayBit.Parallel.Ripple (history)
open Arithmetic (Unitriangular Transform)
set_option maxHeartbeats 13000000
set_option maxRecDepth 8000
set_option Elab.async false

namespace Quad

set_option exponentiation.threshold 24576

def shifted : Trace := (history.reverse.drop 8 ++ history.reverse.take 8).reverse

def batch (p : Nat) : Nat → Nat
  | 0 => page p
  | j+1 => driveMany shifted (batch p j)

def bits (k v : Nat) := Three.word k ||| (v <<< 38)

def apply (k v : Nat) :=
  v ^^^ ((0x4a:Nat).testBit (k%8)).toNat ^^^
  (2*((0xbf80:Nat).testBit (2*(k%8)+v%2)).toNat) ^^^
  (4*((0xf6c99cf3:Nat).testBit (4*(k%8)+v%4)).toNat) ^^^
  (8*((0x00872766a578af33:Nat).testBit (8*(k%8)+v%8)).toNat)

def command (p q : Nat) := q+4*(p%2)
def entry (p q : Nat) := bits (command p q) (p/2)
def final (p q : Nat) := bits (command p q+1) (apply (command p q) (p/2))

def slots : Nat := (2^22528-1)/(2^5632-1)
def turn (p : Nat) :=
  ((page p >>> 44) &&& ((2^5588-1)*slots)) |||
  ([0,1,2,3].foldl (fun y q => y ||| (final p q <<< (5590+5632*q))) 0)

theorem sweep (p : Fin 16) : batch p 64=turn p := by
  revert p
  decide +kernel

def lane (q : Fin 4) (n : Nat) : Fin 512 := ⟨q.val*128+n%128,by omega⟩

def point (p : Fin 16) (q : Fin 4) (n : Nat) :=
  if n=128 then final p q else sample42 (page p) (lane q n)

theorem start (p : Fin 16) (q : Fin 4) : point p q 0=entry p q := by
  revert p q
  decide +kernel

theorem links (p : Fin 16) (q : Fin 4) (n : Fin 128) :
    block (page p) (lane q n)=point p q n <<< 2 ∧
    block (turn p) (lane q n)=point p q (n.val+1) <<< 2 := by
  revert p q n
  decide +kernel

end Quad

end Rule30.Grid.Revisit.Visit
