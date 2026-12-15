import Rule30.CompassBellCrestSplitSimulation
import Rule30.CompassBellCrestSplitDecode

/-!
Fixed alternating and blank periodic exteriors. The installation
on the literal binary source tape is finite, using a left cutoff
calculated from the second operand and a disturbance placed by
the first operand. The stationary detector runs at every tick.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Bell.Crest.Scan.Split
open Pulse (Word)
open Watched (alarm)
open Watched.Control.Seven.Edge (alternating settled)

def width (w : Word) := 6*deadline (height w) (rightCount w)
def raw (w : Word) := board (height w) (leftCount w) (rightCount w)

def code : Encoding where
  left := ⟨[true,false],by decide⟩
  right := ⟨[false],by decide⟩
  start w := 1-↑(width w)
  data w := List.ofFn (fun i : Fin (width w+endAt (height w)) => raw w (1-↑(width w)+↑i.val))

theorem widthSpec (a : Input) : width a.seed=6*deadline a.h a.n := by
  rw [width,heightCorrect,rightCorrect]

theorem dataLength (a : Input) :
    (code.data a.seed).length=6*deadline a.h a.n+endAt a.h := by
  rw [show (code.data a.seed).length=width a.seed+endAt (height a.seed) from List.length_ofFn,
    heightCorrect,widthSpec]

theorem encoded (a : Input) : code.row a.seed=a.row := by
  let t := width a.seed
  have u : t=6*deadline a.h a.n := widthSpec a
  funext i
  rw [Encoding.row]
  by_cases e : i<1-↑t
  · rw [if_pos (show i<code.start a.seed from e),Input.row,west _ _ _ _ (by omega)]
    let k := (-i).toNat-t
    rw [show (-i).toNat=k+6*deadline a.h a.n by unfold k;omega,settled]
    change code.left.read (1-↑t-i-1).toNat=_
    rw [show (1-↑t-i-1).toNat=k by unfold k;omega]
    have b : ∀ z : Fin 2,code.left.read z.val=alternating z.val := by decide +kernel
    simpa only [code,Period.read,List.length_cons,List.length_nil,alternating,Nat.mod_mod]
      using b ⟨k%2,by omega⟩
  rw [if_neg (show ¬i<code.start a.seed from e)]
  change (if h : (i-(1-↑t)).toNat<(code.data a.seed).length then
    (code.data a.seed).get ⟨_,h⟩
    else code.right.read ((i-(1-↑t)).toNat-(code.data a.seed).length))=_
  by_cases c : (i-(1-↑t)).toNat<(code.data a.seed).length
  · rw [dif_pos c]
    simp only [code,List.get_eq_getElem,List.getElem_ofFn]
    rw [show (1-↑(width a.seed):Int)+↑(i-(1-↑t)).toNat=i by unfold t at *;omega,
      raw,heightCorrect,leftCorrect,rightCorrect];rfl
  have d := dataLength a
  rw [dif_neg c,(marker a).2 i (by omega)]
  simp [code,Period.read]

theorem installed (a : Input) : sim.Rel (initial a.seed) (code.row a.seed) := by
  rw [encoded];exact init a

theorem localized (a : Input) : alarm.eventually (code.row a.seed) ↔ accepts a.seed :=
  (sim.correct (installed a)).symm

theorem physicalNonregular : ¬Ring.Peak.Color.regular (fun w => alarm.eventually (code.row w)) :=
  nonregular localized

end Rule30.Rotor.Front.Pair.Compass.Bell.Crest.Scan.Split
