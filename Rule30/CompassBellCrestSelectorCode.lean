import Rule30.CompassBellCrestSelectorLine

namespace Rule30.HiddenTile.Selector
open Pace (width)
open Balance (image)

def lamp (on : Bool) (i : Int) :=
  if i=89 then on else (tile false).testBit (i%26).toNat

def raw (on a b : Bool) (w : List Bool) : Row := fun i =>
  if i<0 then false
  else if i<30 then (layer a b (phase w.length)).testBit i.toNat
  else if i<top 0 w.length then (image 0 (line w)).testBit (i-30).toNat
  else lamp on (i-top 0 w.length)

def size (n : Nat) := 264+510*n

def code (on a b : Bool) : Encoding where
  left := ⟨[false],by decide⟩
  right := ⟨List.ofFn (fun i : Fin 26 => (tile false).testBit i.val),by simp⟩
  start := fun _ => 0
  data := fun w => List.ofFn (fun i : Fin (size w.length) => raw on a b w i.val)

def board (on a b : Bool) := (code on a b).row

theorem encoded (on a b : Bool) (w : List Bool) : board on a b w=raw on a b w := by
  funext i
  simp only [board,Encoding.row,code,Period.read,List.length_ofFn,List.get_eq_getElem,
    List.getElem_ofFn,Int.sub_zero]
  split
  · rw [raw,if_pos (by assumption)];simp
  split
  · rw [show (↑i.toNat:Int)=i by omega]
  next g =>
    unfold size at g
    have z : (↑(510*w.length):Int)+264≤i := by omega
    rw [raw,if_neg (by omega),if_neg (by omega),if_neg (by unfold top;omega),lamp,
      if_neg (by unfold top;omega)]
    congr 1
    unfold top size;omega

theorem launch : ∀i : Fin 234, lamp true i.val=(initial false).testBit i.val :=
  by decide +kernel

theorem installed (a b : Bool) (w : List Bool) : Loaded (board true a b w) 0 a b w := by
  rw [encoded]
  refine ⟨?_,Balance.cold ?_,?_⟩
  · intro i hi
    rw [raw,if_neg (by omega),if_pos (by omega),Int.zero_add,show (↑i:Int).toNat=i by omega]
  · rw [joinPoint,widthLine]
    intro i hi
    rw [raw,if_neg (by omega),if_neg (by omega),if_pos (by unfold top;omega),
      show ((0:Int)+30+↑i-30).toNat=i by omega]
  intro i hi
  rw [raw,if_neg (by unfold top;omega),if_neg (by unfold top;omega),if_neg (by omega),
    show top 0 w.length+↑i-top 0 w.length=↑i by omega]
  exact launch ⟨i,hi⟩

theorem sole (a b : Bool) (w : List Bool) (i : Int) :
    board true a b w i≠board false a b w i ↔ i=top 0 w.length+89 := by
  rw [encoded,encoded,raw,raw]
  by_cases p : i=top 0 w.length+89
  · simp only [if_neg (show ¬i<0 by unfold top at *;omega),
      if_neg (show ¬i<30 by unfold top at *;omega),
      if_neg (show ¬i<top 0 w.length by omega),lamp,
      if_pos (show i-top 0 w.length=89 by omega)]
    exact ⟨fun _ => p,fun _ => by decide⟩
  simp only [lamp,if_neg (show i-top 0 w.length≠89 by omega)]
  simp [p]

theorem receive (a b : Bool) (w : List Bool) :
    Contact (run (board true a b w) (arrival w)) (arrival w) a b (pick w) := by
  simpa only [Int.zero_add] using (installed a b w).physical

theorem result (a b : Bool) (w : List Bool) :
    run (board true a b w) (arrival w+31) (↑(arrival w)+31)=action a b (pick w) := by
  simpa only [Int.zero_add] using (installed a b w).answer

end Rule30.HiddenTile.Selector
