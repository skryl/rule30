import Rule30.CompassBellCrestSwapInstall

/-!
Vary the receiver distance independently of the gate count.
The lower bound for the detector guard still has to be proved.
-/
namespace Rule30.HiddenTile.Turn
open Restart (Bits Past base install installed)

def variableRow (n : Nat) (rs : List Command) : Row := fun i =>
  if i<origin n rs.length then chain n rs i else false

theorem rowPast (n : Nat) (rs : List Command) :
    Past (variableRow n rs) (base (extent n (duration rs.length))) := by
  intro i hi
  rw [variableRow,if_pos (by unfold origin port Buffer.center;unfold base at hi;omega)]
  exact west _ _ i hi

variable (n : Bits → Nat) (f : Bits → List Command) (w : Bits)

def variableCode :=
  install (fun w => extent (n w) (duration (f w).length))
    (fun w => origin (n w) (f w).length+1) (fun w => variableRow (n w) (f w))

theorem capVariable :
    HistoryTag.cap (variableCode n f) w=origin (n w) (f w).length+1 := by
  simp only [HistoryTag.cap,variableCode,install,List.length_ofFn]
  unfold origin port Buffer.center base
  omega

theorem flexible :
    State ((HistoryTag.attach (variableCode n f)).row w) (n w) false (f w) := by
  have p := installed (size:=fun w => extent (n w) (duration (f w).length))
    (endAt:=fun w => origin (n w) (f w).length+1)
    (row:=fun w => variableRow (n w) (f w)) (w:=w) (rowPast _ _)
  change ∀ i,i<origin (n w) (f w).length+1 →
    (variableCode n f).row w i=variableRow (n w) (f w) i at p
  have g (i : Int) (l : i≤origin (n w) (f w).length) :
      (HistoryTag.attach (variableCode n f)).row w i=variableRow (n w) (f w) i :=
    (HistoryTag.below _ _ (by rw [capVariable];omega)).trans (p i (by omega))
  constructor
  · rw [g _ (Int.le_refl _),variableRow,if_neg (by omega)]
  intro i hi
  rw [g _ (by omega),variableRow,if_pos hi]

theorem variableSize :
    ((HistoryTag.attach (variableCode n f)).data w).length=
      282*(n w)+371*(f w).length+578+2*w.length+2 := by
  rw [HistoryTag.extent,HistoryTag.tip,capVariable]
  simp only [variableCode,install]
  unfold origin port Buffer.center base extent Buffer.amount Buffer.endTime Buffer.spanTime
  unfold Buffer.duration duration
  omega

end Rule30.HiddenTile.Turn
