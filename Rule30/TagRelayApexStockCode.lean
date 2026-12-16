import Rule30.TagRelayApexStock

/-! One finite encoding for all of the distances in the lane theorem. -/
namespace Rule30.TagRelay.Apex.Fixed
open HiddenTile.Holly.Home.Sixteen (Nibble code)
open Rotor.Front.Pair.Compass (bit stock)

set_option maxRecDepth 12000
set_option maxHeartbeats 40000000

variable {n : Nat}

def background : Period := ⟨List.ofFn (fun r : Fin 101 => bit (-3909-r.val)),
  by rw [List.length_ofFn];decide⟩

private def board (d : Nat) (label : List Bool → Nibble) : Encoding where
  left := background
  right := ⟨[false],by decide⟩
  start := fun _ => -3967
  data := fun w => List.ofFn (fun r : Fin d => install (label w) (-3967+r.val))

def encoder := board 4005

private theorem width (d : Nat) (label : List Bool → Nibble) (w : List Bool) :
    ((board d label).data w).length=d := by rw [board,List.length_ofFn]

theorem size (label : List Bool → Nibble) (w : List Bool) :
    ((encoder label).data w).length=4005 := width 4005 label w

private theorem outside (i : Nibble) (k : Nat) (l : 38≤k) :
    (code i).testBit k=false := by
  have a : code i<2^38 := by
    clear k l
    decide +revert +kernel
  have e := congrArg (fun z : Nat => z.testBit k) (Nat.mod_eq_of_lt a)
  change (code i % 2^38).testBit k=(code i).testBit k at e
  rw [Nat.testBit_mod_two_pow] at e
  simp [show ¬ k<38 by omega] at e
  exact e

private theorem literal (d : Nat) (h : d=4005) (label : List Bool → Nibble) (w : List Bool) :
    (board d label).row w=install (label w) := by
  funext j
  rw [Encoding.row]
  simp only [board,List.length_ofFn,List.get_eq_getElem,List.getElem_ofFn]
  split
  · rename_i l
    rw [install,if_pos (by omega),lower,if_pos l,stock]
    simp only [background,Period.read,List.length_ofFn,List.get_eq_getElem,List.getElem_ofFn]
    exact bit.same (by omega)
  split
  · rw [show -3967+↑(j- -3967).toNat=j by omega]
  rw [install,if_neg (by omega),outside _ _ (by omega)]
  simp [Period.read]

theorem physical (label : List Bool → Nibble) (w : List Bool) :
    (encoder label).row w=install (label w) := literal 4005 rfl label w

theorem encoded (label : List Bool → Nibble) (w : List Bool) (l : 148≤n) :
    Corridor (start ((encoder label).row w)) n (label w) := by
  rw [physical]
  exact sent (ready _) l

end Rule30.TagRelay.Apex.Fixed
