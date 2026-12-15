import Rule30.CompassBellCrestTempoGateCode

/-! For two unmodified scans differing at one initial site, every
later literal can have opposite influence and the stationary alarm
can have opposite truth values. -/
namespace Rule30.HiddenTile.Difference.Pivot.Tempo.Gate
open Restart (Bits)
open Port (port center)

theorem above (bs : Bits) (i : Int) (hi : first bs.length+10≤i) :
    code.row bs i=Station.code.right.read (i-(first bs.length+10)).toNat :=
  Register.abovePatch (fun w => size w.length) (fun w => first w.length+10)
    send bs i hi (by dsimp only [first,origin,port,center];omega)

theorem single (b : Bool) (bs : Bits) :
    code.row ((!b)::bs)=Five.Stock.flip (code.row (b::bs)) (first (bs.length+1)-1) := by
  funext i
  let j := first (bs.length+1)
  have h := initial ((!b)::bs)
  have f := (initial (b::bs)).command
  by_cases l : i<j
  · exact (h.2 i l).trans (f.2 i l).symm
  by_cases m : i<j+10
  · have a := (h.1 (i-j).toNat (by omega)).trans (f.1 (i-j).toNat (by omega)).symm
    change code.row ((!b)::bs) (j+↑(i-j).toNat)=Five.Stock.flip (code.row (b::bs)) (j-1) (j+↑(i-j).toNat) at a
    rwa [show j+↑(i-j).toNat=i by omega] at a
  change code.row _ i=Five.Stock.flip _ (j-1) i
  rw [Five.Stock.flip,if_neg (by omega),above _ i (by change j+10≤i;omega),
    above (b::bs) i (by change j+10≤i;omega)]
  rfl

def ones (n : Nat) : Bits := List.replicate n true

theorem reversed (s : Bool) (n : Nat) : execute (!s) (ones n)=(!execute s (ones n)) := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih =>
    rw [show ones (n+1)=true::ones n by rw [ones,ones,List.replicate_succ],
      execute,execute,nand,nand,Bool.and_true,Bool.and_true,ih (!s)]

theorem divergent (bs : Bits) (n : Nat) :
    let as := false::ones n
    let cs := true::ones n
    let j := whereAt as (true::bs)
    let x := image as (true::bs)
    let y := image cs (true::bs)
    x (j-1)=true ∧ y (j-1)=true ∧ x (j+8)≠y (j+8) ∧
      (Stock.asked x j ↔ ¬Stock.asked y j) := by
  have g := cells (false::ones n) bs true
  have h := cells (true::ones n) bs true
  dsimp only at g h ⊢
  have f : whereAt (false::ones n) (true::bs)=whereAt (true::ones n) (true::bs) := rfl
  refine ⟨g.1,h.1,?_,?_⟩
  · rw [g.2.1,f,h.2.1,←runScan,←runScan,execute,execute,
      show nand true true=(!(nand true false)) by rfl,reversed]
    cases execute (nand true false) (ones n) <;> decide
  rw [g.2.2.2,f,h.2.2.2,←runScan,←runScan,execute,execute,
    show nand true true=(!(nand true false)) by rfl,reversed]
  cases execute (nand true false) (ones n) <;> decide

theorem contrast (n : Nat) :
    (detector.eventually (code.row (false::ones n)) ↔
      ¬detector.eventually (code.row (true::ones n))) := by
  rw [eventually,eventually,←runScan,←runScan,execute,execute,
    show nand true true=(!(nand true false)) by rfl,reversed]
  cases execute (nand true false) (ones n) <;> decide

end Rule30.HiddenTile.Difference.Pivot.Tempo.Gate
