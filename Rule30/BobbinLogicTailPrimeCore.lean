import Rule30.BobbinRelayRailTwentyThreeParallelFieldPairTrioLogicTile
import Rule30.ComplexityActions

/-!
Five raw fields carry a period-twelve trace unchanged. X and Y are
words in these fields. All bits are stored literally in increasing
ray order, with the least significant bit first.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
open RingScan

namespace Field.Pair.Prime
open Fifteen Branch Pick Short Twin Stage Growth
open Carry Shadow.Control Counter
open Ripple (history)

set_option Elab.async false
set_option maxHeartbeats 14000000
set_option maxRecDepth 14000
set_option exponentiation.threshold 2048

def pattern : Rule30.Complexity.Actions.Cell → Trace
  | 0 => digits "20012201220122002121201212"
  | 1 => digits "2002121212220"
  | 2 => digits "212012"
  | 3 => digits "200202000202"
  | _ => digits "20020200212"

abbrev Tile := Fin 5

def rays : Tile → Nat
  | 0 => 14
  | 1 => 20
  | 2 => 34
  | 3 => 48
  | _ => 62

def bits : Tile → Nat
  | 0 => 0x3e28
  | 1 => 0xf8ba8
  | 2 => 0x3e2f18ba8
  | 3 => 0xf8bc62f18ba8
  | _ => 0x3e2f18bc62f18ba8

def place (a : Tile) (s : Tape) := Rec.concat (bits a).testBit (rays a) s

def tape : List Tile → Tape → Tape
  | [], s => s
  | a::w, s => place a (tape w s)

def span : List Tile → Nat
  | [] => 0
  | a::w => rays a + span w

def X : List Tile := [2,2,2,2,1,2,1,1,2,2,2,2,2,1,2,1,2,1,2,1,2,1,1,2]
def lead : List Tile := [2,1,2,3,1,2,0,4,4,1,2,1,1,1,2,2,1,2,1,1,2]
def Y := lead ++ X ++ X

theorem tape_append (u v : List Tile) (s : Tape) :
    tape (u++v) s=tape u (tape v s) := by
  induction u with
  | nil => rfl
  | cons a u ih => rw [List.cons_append,tape,ih,tape]

theorem span_append (u v : List Tile) :
    span (u++v)=span u+span v := by
  induction u with
  | nil => simp [span]
  | cons a u ih => rw [List.cons_append,span,ih,span,Nat.add_assoc]

theorem tail (w : List Tile) (s : Tape) : drop (tape w s) (span w)=s := by
  induction w with
  | nil => funext i; simp [tape,span,drop]
  | cons a w ih =>
    rw [tape,place,span,Rec.split,Rec.tail]
    exact ih

theorem early (w : List Tile) (s t : Tape) (i : Nat) (h : i<span w) :
    tape w s i=tape w t i := by
  induction w generalizing i with
  | nil => simp [span] at h
  | cons a w ih =>
    rw [tape,tape,place,place,Rec.concat,Rec.concat]
    split
    · rfl
    · rw [span] at h
      exact ih _ (by omega)

theorem steadyTile (a : Tile) : Steady history history (bits a) (rays a) := by
  apply steady <;> decide +revert +kernel

end Field.Pair.Prime
end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
