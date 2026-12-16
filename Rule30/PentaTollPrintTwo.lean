import Rule30.PentaTollPrintEdit
import Rule30.PentaDifferenceCode

/-! A 62-column output for the two-rule Slant table. The columns
comprise all 24 commands and the next two generated records, plus
their lists of high phases. The lengths of the second record and
its phase list depend on the command. -/
namespace Rule30.Penta.Toll.Chart.Two
open Rule30.Penta.Slant
open Slant.Difference (control packet diff compress records writes finalWrite sourceWord)
open Rule30.HiddenTile.Ivy.Fifo (Word)
set_option Elab.async false
set_option maxRecDepth 4000

def masks : List Mask := [
   0,15,15,15,15, 0, 0,12, 0, 5, 0,15,15, 0,15, 0,15,15,15, 0, 0, 3, 0,10,
   0,15, 0, 0,15, 0, 0, 2, 9, 6, 9, 6, 9, 4, 2, 9, 4, 0,
   0,15, 0, 9, 0, 9, 6, 9, 0, 0,
  15, 0, 6, 6, 6, 9,15, 9, 9, 9]

def table : Table := ⟨masks,by decide,diff⟩
def highs1 (p : Pair) := Slant.highs 0 (packet p)
def nextWrite (p : Pair) := produced (highs1 p)
def highs2 (p : Pair) := Slant.highs 0 (nextWrite p)
def rest := produced (Slant.highs 0 finalWrite)
def width (p : Pair) := if diff p then 8 else 10
def pad (n : Nat) (w : Word) := w++List.replicate (n-w.length) false

theorem size (p : Pair) :
    (nextWrite p).length=width p ∧ (highs1 p).length=6 ∧ highs2 p=compress p := by
  rcases p with ⟨_|_,_|_⟩ <;> decide +kernel

theorem prints (p : Pair) :
    written masks p=control p ++ packet p ++ pad 10 (nextWrite p) ++ highs1 p ++ pad 4 (highs2 p) := by
  rcases p with ⟨_|_,_|_⟩ <;> decide +kernel

theorem parts (p : Pair) :
    let v := written masks p
    v.take 24=control p ∧ (v.drop 24).take 18=packet p ∧
    (v.drop 42).take (width p)=nextWrite p ∧ (v.drop 52).take 6=highs1 p ∧
    (v.drop 58).take (width p-6)=highs2 p ∧ v[33]?=some (diff p) := by
  rcases p with ⟨_|_,_|_⟩ <;> decide +kernel

theorem segments (s : Difference.Data) :
    produced (Slant.highs 0 (Difference.written s))=s.flatMap nextWrite++rest := by
  induction s with
  | nil => rfl
  | cons p s ih =>
    rw [show Difference.written (p::s)=packet p++Difference.written s by simp [Difference.written,writes],
      Slant.concat,Difference.low (k:=0+(packet p).length) (by
        rw [(Difference.localWrite p).2.1]),
      show produced (Slant.highs 0 (packet p) ++ Slant.highs 0 (Difference.written s))=
        nextWrite p ++ produced (Slant.highs 0 (Difference.written s)) from List.flatMap_append,
      ih,List.flatMap_cons,List.append_assoc]

theorem secondSweep (s : Difference.Data) :
    let w := sourceWord s
    tape w (w.length+(tape w w.length).length)=s.flatMap nextWrite++rest := by
  dsimp only
  rw [sweep,Difference.sweepOne,Difference.low (k:=(sourceWord s).length)
    (by rw [(Difference.size s).1];omega),segments]

end Rule30.Penta.Toll.Chart.Two
