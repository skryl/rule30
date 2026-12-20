import Rule30.GridRevisitMajorityTrailSelect
import Rule30.BobbinLogicTailPrimeCheck
import Rule30.BobbinRelayRailTwentyThreeParallelFieldPairTrioLogicStoreFlowProject

/-!
A recurrent 16-state shift register in the leading trits of a delayed pulse marker. The low register is the newest write.
-/
namespace Rule30.Grid.Revisit.Majority
open RingScan Carry
open ForwardLoom.Bobbin.Relay
open Rail Profile Fifteen Branch Pick Short Twin Growth
open Shadow.Control Counter
open TwentyThree.ArrayBit.Parallel Field
open Twin.Stage Field.Pair.BoundaryPulse
set_option maxHeartbeats 7000000
set_option maxRecDepth 9000
set_option Elab.async false

namespace Trail
variable {x y s : Tape} {n i j k : Nat} {a b c : Carry} {u v w : Trace}
open Field.Pair.Prime
open Field.Pair.Trio (Panel)
abbrev Word := Fin 16

def marker : Word → Trace
  | 0 => digits "2002020122002122120020200212212012201220122002"
  | 1 => digits "2002020122212122001220122002122121212121212121"
  | 2 => digits "20020201220021221212122001220121200202001"
  | 3 => digits "200202012221212201212220212122201"
  | 4 => digits "200202012200212212002020021212120200121202"
  | 5 => digits "20020201222121220012201220121202020122012200122"
  | 6 => digits "20020201220021221212122020212122202121221"
  | 7 => digits "20020201222121220121222020020202020"
  | 8 => digits "2002020122002122120020200212212012201220122001"
  | 9 => digits "2002020122212122001220122002122121212121212122"
  | 10 => digits "20020201220021221212122001220121200212122201"
  | 11 => digits "200202012221212201212220212122202121202"
  | 12 => digits "200202012200212212002020021212120200121201"
  | 13 => digits "20020201222121220012201220121202020122012200121"
  | 14 => digits "200202012200212212121220202121212000212220"
  | _ => digits "20020201222121220121222020020202021"

def short : Fin 4 → Trace
  | 0 => digits "2002020122002122120020200212"
  | 1 => digits "20020201222121220012201220"
  | 2 => digits "200202012200212212121220"
  | _ => digits "2002020122212122012122202"
def tip (i : Word) : Fin 4 := ⟨i.val%4,by omega⟩
def change (i : Word) (b : Bool) : Word := ⟨(2*i.val+b.toNat)%16, by omega⟩
def first (i : Fin 4) : Bool := i.val.testBit 1
def last (i : Fin 4) : Bool := i.val.testBit 0
def output (i : Fin 4) : Field.Pair.Bits := (!(last i), !(first i) && last i)

def word : Bool → List Tile
  | false => [0,0,2,0]
  | true => [0,0,1,0,0]

def boot : List Tile := [0,0,2,0,0,0,2,0,0,0,2,0,0,0,2,0,0,0,2,0]
def emit : List Tile := [0,1,1,0,1,2,1,1,0,0,0,0]

theorem piece (i : Word) : ∃v,marker i=short (tip i)++v := by
  generalize h : short (tip i)=s
  refine ⟨(marker i).drop s.length,?_⟩
  subst s
  decide +revert +kernel

theorem shiftSpan (b : Bool) : span (word b)=76 := by cases b <;> rfl
theorem bootSpan : span boot=380 := rfl
theorem emitSpan : span emit=218 := rfl

end Trail

end Rule30.Grid.Revisit.Majority
