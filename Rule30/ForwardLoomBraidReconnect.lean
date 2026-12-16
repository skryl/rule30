import Rule30.ForwardLoomBraidStore
import Rule30.ForwardLoomRejoinExample

/-! A common sixty-tick entry time for all sixteen operations. The choice
of western rail depends only on the opcode and further raw inputs. Both
operands and a one-cell result intervention are quantified afterwards. -/
namespace Rule30.ForwardLoom.Braid.Bridge
open Seam Watched.Control

def extra (f : Key) := (65085:Nat).testBit f.val
def mask (f : Key) : Nat :=
  [716319936,715191426,715881341,716318478,717814563,695603613,713355291,714570370,
   714397870,714396258,713652595,715414611,714701152,721215983,715678318,715678313][f.val]!
def side (f : Key) : Nat :=
  [69665,262409,0,65569,262144,18944,2099332,9,
   132097,2229264,1048580,32,2097288,2048,67841,67842][f.val]!

def firstRail (f : Key) : Rejoin.Plan :=
  List.ofFn fun i : Fin 6 => ((mask f).testBit i.val,(side f).testBit i.val)
def lastRail (f : Key) : Rejoin.Plan :=
  List.ofFn fun i : Fin 24 => ((mask f).testBit (6+i.val),(side f).testBit (6+i.val))

def record (f : Key) (a b : Bool) : Nat :=
  (gate f (extra f)).bits ||| ((State.word ⟨a,true,false,b⟩) <<< 22)
def written (f : Key) (a b : Bool) := Rejoin.sweep (firstRail f) (record f a b)
def stored (f : Key) (a b flip : Bool) :=
  if flip then Recall.toggle (written f a b) 20 else written f a b
def result (f : Key) (a b flip : Bool) := evaluate f a b ^^ flip
def arrived (f : Key) (a b flip : Bool) :=
  Rejoin.sweep (lastRail f) (stored f a b flip)

theorem firstSize (f : Key) : (firstRail f).length=6 := List.length_ofFn
theorem lastSize (f : Key) : (lastRail f).length=24 := List.length_ofFn

set_option maxHeartbeats 50000000
set_option maxRecDepth 6000

theorem launch : ∀f : Key,∀a b : Bool,Rejoin.fits (firstRail f) (record f a b)=true := by
  decide +kernel

theorem contact : ∀f : Key,∀a b flip : Bool,
    Rejoin.fits (lastRail f) (stored f a b flip)=true := by
  decide +kernel

theorem port : ∀f : Key,∀a b flip : Bool,
    (stored f a b flip).testBit 20=result f a b flip ∧
    ((stored f a b flip) >>> 12)%512=State.word ⟨result f a b flip,true,false,extra f⟩ := by
  decide +kernel

theorem target : ∀f : Key,∀a b flip : Bool,
    Holds (arrived f a b flip) (!(!(result f a b flip))) := by
  unfold Holds inside
  decide +kernel

theorem initialCells : ∀f : Key,∀a b : Bool,∀k : Fin 31,
    (record f a b).testBit k.val=
      if k.val=30 then a else if k.val=22 then b else (record f false false).testBit k.val := by
  decide +kernel

theorem small : ∀f : Key,∀a b : Bool, record f a b<2^31 := by decide +kernel

end Rule30.ForwardLoom.Braid.Bridge
