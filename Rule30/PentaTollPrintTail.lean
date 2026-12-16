import Rule30.PentaTollPrintTwo

/-! Two fixed terminal turns supply the remaining digits.
Their contents and the spacing of all gates depend only on
the number of records. -/
namespace Rule30.Penta.Toll.Chart.Two
open Rule30.Penta.Slant
open Slant.Difference (finish finalWrite sourceWord)
open Rule30.HiddenTile.Ivy.Fifo (Word)
open Rule30.HiddenTile.Holly.Home (period)
set_option Elab.async false

def constMask (b : Bool) : Mask := if b then 15 else 0
def constant (w : Word) (h : w.length=62) : Table :=
  ⟨w.map constMask,by rw [List.length_map,h],fun _ => false⟩
def footer := constant (finish++finalWrite) (by decide +kernel)
def tail := constant (pad 62 rest) (by decide +kernel)
def tables (n i : Nat) := if i<n then table else if i=n then footer else tail
def pairs (s : Difference.Data) (i : Nat) := s[i]?.getD (false,false)
def raw (s : Difference.Data) := board (tables s.length) (pairs s)
def format (s : Difference.Data) :=
  Toll.code (prog (tables s.length) (pairs s)) (s.length+1) 1
    (Binary.state false) (fun _ => Binary.state false)
def install (w : Word) := (format (Difference.parse w)).row []

def panel (x : Row) (i : Nat) := vector (run x (period*i)) 62
def book (x : Row) (n : Nat) := (List.range n).map (panel x)

theorem encoded (s : Difference.Data) : install (sourceWord s)=raw s := by
  rw [install,Difference.parsedSource]
  apply built _ _ _ _ (by decide)
  · intro k l
    rw [tables,tables,if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega)]
  intro k l
  rw [pairs,pairs,List.getElem?_eq_none (by omega),List.getElem?_eq_none (by omega)]

theorem known (w : Word) (p : Pair) : written (w.map constMask) p=w := by
  induction w with
  | nil => rfl
  | cons b w ih =>
    rw [List.map_cons,written,List.map_cons,show get (constMask b) p=b from
      (by decide +kernel : ∀b x y : Bool,get (constMask b) (x,y)=b) b p.1 p.2]
    exact congrArg (List.cons b) ih

theorem printAt (s : Difference.Data) (i : Nat) :
    panel (raw s) i=written (tables s.length i).codes (pairs s i) :=
  (physical (tables s.length) (pairs s) i).2.2.2.1

theorem ends (s : Difference.Data) :
    panel (raw s) s.length=finish++finalWrite ∧
    panel (raw s) (s.length+1)=pad 62 rest := by
  rw [printAt,printAt,tables,tables,if_neg (by omega),if_pos rfl,if_neg (by omega),
    if_neg (by omega)]
  exact ⟨known _ _,known _ _⟩

theorem body (s : Difference.Data) : book (raw s) s.length=s.map (written masks) := by
  apply List.ext_getElem
  · simp only [book,List.length_map,List.length_range]
  intro i a h
  rw [List.length_map] at h
  simp only [book,List.getElem_map,List.getElem_range,printAt,tables,if_pos h,
    pairs,List.getElem?_eq_getElem h]
  rfl

end Rule30.Penta.Toll.Chart.Two
