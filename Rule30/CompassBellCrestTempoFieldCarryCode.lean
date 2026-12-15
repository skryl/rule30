import Rule30.CompassBellCrestTempoFieldCarryEdit

/-! One finite patch between the period-143 western background
and a blank east. Its length depends only on the card count. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Carry
open Pulse (Word)
open Rule30.HiddenTile.Difference.Pivot.Five.Stock (flip)

def start (u : List Card) := slot u.length u
def size (u : List Card) := 151+15637*u.length
def board (u : List Card) (a : Bool) : Row := fun i =>
  if i<start u then build u.length u i else if i=start u then a else false

theorem position (u : List Card) : start u=159+15637*↑u.length := by
  rw [start,slot,tapPosition]
  omega

theorem ready (u : List Card) (a : Bool) : Ready (board u a) u.length u a := by
  constructor
  · rw [board,start,if_neg (by omega),if_pos rfl]
  intro i hi
  rw [board,start,if_pos hi]

theorem single (u : List Card) (a : Bool) :
    board u (!a)=flip (board u a) (start u) := by
  funext i
  rw [Rule30.HiddenTile.Difference.Pivot.Five.Stock.flip,board,board]
  by_cases h : i=start u
  · rw [h,if_pos rfl,if_neg (by omega),if_pos rfl,if_neg (by omega),if_pos rfl]
  rw [if_neg h,if_neg h,if_neg h]

abbrev Compiler := Word → List Card × Bool

def code (f : Compiler) : Encoding where
  left := Rounds.left
  right := Watched.code.right
  start _ := site 0
  data w := List.ofFn fun i : Fin (size (f w).1) =>
    board (f w).1 (f w).2 (site 0+↑i.val)

theorem width (f : Compiler) (w : Word) : ((code f).data w).length=151+15637*(f w).1.length :=
  List.length_ofFn

theorem encoded (f : Compiler) (w : Word) :
    (code f).row w=board (f w).1 (f w).2 := by
  funext i
  rw [Encoding.row]
  dsimp only [code]
  split
  · rename_i h
    rw [base (ready _ _).finish _ h]
    simp only [Rounds.left,Period.read,List.get_eq_getElem,List.getElem_ofFn,List.length_ofFn]
    exact Flare.same (by omega)
  split
  · simp only [List.get_eq_getElem,List.getElem_ofFn]
    rw [show site 0+↑(i-site 0).toNat=i by omega]
  rename_i h
  rw [List.length_ofFn,size] at h
  have p := position (f w).1
  have r : site 0=9 := by decide
  rw [board,if_neg (by omega),if_neg (by omega)]
  simp [Watched.code,Period.read]

theorem runs (f : Compiler) (w : Word) :
    Ready ((code f).row w) (f w).1.length (f w).1 (f w).2 := by
  rw [encoded]
  exact ready _ _

theorem watches (f : Compiler) (w : Word) (i : Nat) :
    Column.Heartbeat.breaks ((code f).row w) i ↔
      eval (f w).1 (f w).2=true ∧ i=dateAt (f w).1.length := (runs f w).alarm i

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Carry
