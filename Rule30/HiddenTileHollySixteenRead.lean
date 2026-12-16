import Rule30.HiddenTileHollySixteenSpin

/-! Four simultaneous physical taps before the next phase, and
another four taps after the common launch. Both maps are bijections. -/
namespace Rule30.HiddenTile.Holly.Home.Sixteen
open Rule30.Packet (evolve)
open Fir (view)
open Routing.Op (LeftEq)

def live (i : Nibble) : Nibble :=
  [2,4,1,8,0,5,11,9,15,14,12,13,6,3,7,10][i.val]!
def readLive (v : Nibble) : Nibble :=
  [4,2,0,13,1,5,12,14,3,7,15,6,10,11,9,8][v.val]!
def sentBits (i : Nibble) : Nibble :=
  [1,7,10,0,2,13,14,9,8,15,6,11,5,3,12,4][i.val]!
def readSent (v : Nibble) : Nibble :=
  [3,0,4,13,15,12,10,1,8,7,2,11,14,5,6,9][v.val]!

def tap (j : Fin 4) : Nat := [15,19,23,24][j.val]!
def bitSite (j : Fin 4) : Nat := [262,268,278,293][j.val]!
def imageAtTen (i : Nibble) := evolve (packed i) 10

set_option maxHeartbeats 70000000
set_option maxRecDepth 5000

theorem encoded (v : Nibble) :
    live (readLive v)=v ∧ sentBits (readSent v)=v ∧
    readLive (live v)=v ∧ readSent (sentBits v)=v := by decide +revert +kernel

private theorem atTen (i : Nibble) :
    inspect 38 (imageAtTen i) 10 (23+span i) (packed i) 65535 (routeBits i)=true := by
  decide +revert +kernel

private theorem liveMap : ∀i : Nibble,∀j : Fin 4,
    (imageAtTen i).testBit (13+tap j)=(live i).val.testBit j.val := by decide +kernel

private theorem sentMap : ∀i : Nibble,∀j : Fin 4,
    (pulse i).testBit (bitSite j)=(sentBits i).val.testBit j.val := by decide +kernel

variable {x y : Row} {i : Nibble}

theorem Ready.taps (g : Ready x (feed y) i) (j : Fin 4) :
    run x 10 (tap j)=(live i).val.testBit j.val := by
  have h := (confirm (Edge.begin g.body) (atTen i)).1
  have l : 13+tap j<38 := by decide +revert +kernel
  rw [←liveMap,h _ l,Ruler.frame,Fir.view_run,view]
  congr 1;omega

theorem Ready.output (g : Ready x (Launch y) i) (j : Fin 4) :
    run x 653 (-646+↑(bitSite j))=(sentBits i).val.testBit j.val := by
  have h := launch g
  have l : bitSite j<400 := by decide +revert +kernel
  have r := h.2 _ l
  rw [Int.zero_add,start,view,sentMap] at r
  exact r

end Rule30.HiddenTile.Holly.Home.Sixteen
