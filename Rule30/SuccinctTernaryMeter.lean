import Rule30.SuccinctTernaryStream
import Rule30.SuccinctTernaryWires

/-!
A second cyclic layout counts occurrences of carry two in a physical
pulse counter. A fixed nondestructive read precedes each addition.
A controlled increment follows it, preserving the carry marker for
the next addition. No decision enters the launch row.
-/
namespace Rule30.Succinct.Ternary
open RingScan
open ForwardLoom.Bobbin.Relay
open Rail.Profile.TwentyThree.ArrayBit.Parallel
open Field Field.Pair Field.Pair.Prime
open Rail.Profile.Fifteen Branch Pick Short Twin Stage Growth
open Shadow.Control Counter
open SelectMap
set_option Elab.async false
set_option maxHeartbeats 2500000
set_option maxRecDepth 12000

namespace Meter
open Weight (Op)
open Switch (load_append load_early load_late)

def test := Op.read.tiles
def bump := (Op.inc 1).tiles
def group (r : Value) := test ++ SelectMap.layout r record ++ bump
def part (r : Value) := test ++ SelectMap.layout r front

def blocks (s : Stream) : Nat → List Tile
  | 0 => []
  | j+1 => blocks s j ++ group (s j)

def fields (s : Stream) (j : Nat) := blocks s j ++ part (s j)

def launch (s : Stream) : Tape := fun i =>
  Switch.load (group (s (i/195134))) Switch.zero (i%195134)

def source (s : Stream) := Rec.concat (steps Finger.header 2) 36 (launch s)
def start (s : Stream) := RingScan.row (source s)

theorem leadSize : span test=8912 := Op.span_tiles _
theorem tailSize : span bump=12940 := Op.span_tiles _

theorem groupSize (r : Value) : span (group r)=195134 := by
  rw [group,span_append,span_append,leadSize,tailSize,SelectMap.span_eq,sizes.2.2.1]

theorem count (s : Stream) (j : Nat) : span (blocks s j)=195134*j := by
  induction j with
  | zero => rfl
  | succ j ih => rw [blocks,span_append,ih,groupSize,Nat.mul_succ]

theorem fieldSize (s : Stream) (j : Nat) : span (fields s j)=195134*j+98064 := by
  rw [fields,span_append,count,part,span_append,leadSize,SelectMap.span_eq,sizes.1]

theorem extendFields (s : Stream) (j : Nat) :
    blocks s (j+1)=fields s j ++ (SelectMap.layout (s j) back ++ bump) := by
  rw [blocks,group,record,joinLayout,fields,part]
  simp only [List.append_assoc]

theorem address (s : Stream) (j i : Nat) (h : i<195134) :
    launch s (195134*j+i)=Switch.load (group (s j)) Switch.zero i := by
  rw [launch,show (195134*j+i)/195134=j by omega,show (195134*j+i)%195134=i by omega]

theorem agrees (s : Stream) (j i : Nat) (h : i<195134*j) :
    launch s i=Switch.load (blocks s j) Switch.zero i := by
  induction j with
  | zero => omega
  | succ j ih =>
    rw [blocks,load_append]
    by_cases b : i<195134*j
    · exact (ih b).trans (load_early _ _ _ _ (by rw [count];exact b))
    rw [load_late _ _ _ (by rw [count];omega),count]
    have e := address s j (i-195134*j) (by omega)
    rw [show 195134*j+(i-195134*j)=i by omega] at e
    exact e

theorem full (s : Stream) (j i : Nat) (h : i<36+195134*j) :
    source s i=SelectMap.seed (blocks s j) i := by
  rw [source,SelectMap.seed,Rec.concat,Rec.concat]
  split
  · rfl
  exact agrees s j _ (by omega)

theorem early (s : Stream) (j i : Nat) (h : i<36+195134*j+98064) :
    source s i=SelectMap.seed (fields s j) i := by
  rw [full s (j+1) i (by omega),extendFields,SelectMap.seed,SelectMap.seed,Rec.concat,Rec.concat]
  split
  · rfl
  rw [load_append]
  exact load_early _ _ _ _ (by rw [fieldSize];omega)

end Meter
end Rule30.Succinct.Ternary
