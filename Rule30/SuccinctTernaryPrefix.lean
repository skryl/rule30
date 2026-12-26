import Rule30.SuccinctTernaryRecord

/-!
The infinite physical input. Every negative site outside a fixed
header reads a constant or one bit of exactly one stream at exactly
one index. Neither earlier carries nor an execution length enter the
row. Every complete record and every partial sum tap have the same
launch prefix as the corresponding finite Prime board.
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

open Switch (load_append load_early load_late)

def strip (s : Stream) : Tape := fun i =>
  Complexity.Positive.load (s (i/173282)) (SelectMap.position record (i%173282))

def source (s : Stream) := Rec.concat (steps Finger.header 2) 36 (strip s)
def start (s : Stream) := RingScan.row (source s)

/-- Lists only index finite regions of the proof. -/
def blocks (s : Stream) : Nat → List Tile
  | 0 => []
  | j+1 => blocks s j ++ SelectMap.layout (s j) record

def partials (s : Stream) (j : Nat) := blocks s j ++ SelectMap.layout (s j) front

theorem width (s : Stream) (j : Nat) : span (blocks s j)=173282*j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [blocks,span_append,ih,SelectMap.span_eq,sizes.2.2.1,Nat.mul_succ]

theorem partialWidth (s : Stream) (j : Nat) : span (partials s j)=173282*j+89152 := by
  rw [partials,span_append,width,SelectMap.span_eq,sizes.1]

theorem joinLayout (r : Value) (u v : Script Index) :
    SelectMap.layout r (u++v)=SelectMap.layout r u ++ SelectMap.layout r v := by
  induction u with
  | nil => rfl
  | cons a u ih =>
    cases a
    rw [List.cons_append,SelectMap.layout,SelectMap.layout,ih,List.append_assoc]

theorem extend (s : Stream) (j : Nat) :
    blocks s (j+1)=partials s j ++ SelectMap.layout (s j) back := by
  rw [blocks,record,joinLayout,partials,List.append_assoc]

theorem address (s : Stream) (j i : Nat) (h : i<173282) :
    strip s (173282*j+i)=Switch.load (SelectMap.layout (s j) record) Switch.zero i := by
  have m : (173282*j+i)/173282=j := by omega
  have n : (173282*j+i)%173282=i := by omega
  rw [strip,m,n,SelectMap.projected]

theorem agrees (s : Stream) (j i : Nat) (h : i<173282*j) :
    strip s i=Switch.load (blocks s j) Switch.zero i := by
  induction j with
  | zero => omega
  | succ j ih =>
    rw [blocks,load_append]
    by_cases b : i<173282*j
    · exact (ih b).trans (load_early _ _ _ _ (by rw [width];exact b))
    rw [load_late _ _ _ (by rw [width];omega),width]
    have e := address s j (i-173282*j) (by omega)
    rw [show 173282*j+(i-173282*j)=i by omega] at e
    exact e

theorem full (s : Stream) (j i : Nat) (h : i<36+173282*j) :
    source s i=SelectMap.seed (blocks s j) i := by
  rw [source,SelectMap.seed,Rec.concat,Rec.concat]
  split
  · rfl
  exact agrees s j _ (by omega)

theorem early (s : Stream) (j i : Nat) (h : i<36+173282*j+89152) :
    source s i=SelectMap.seed (partials s j) i := by
  rw [full s (j+1) i (by omega),extend,SelectMap.seed,SelectMap.seed,Rec.concat,Rec.concat]
  split
  · rfl
  rw [load_append]
  exact load_early _ _ _ _ (by rw [partialWidth];omega)

end Rule30.Succinct.Ternary
