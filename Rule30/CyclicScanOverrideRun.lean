import Rule30.CyclicScanOverride

/-! One changed cell on any quiet trial forces both positive alarms.
The same travel and all-time separation arguments apply to this new
launch. No statement here assumes that the reverse edit is symmetric. -/
namespace Rule30.CyclicScan
open HiddenTile HiddenTile.Pace HiddenTile.Pace.Piece
open Ruler (frame)
set_option Elab.async false

variable {x : Row}

abbrev Start (x : Row) := Installed x 60 (Balance.blanks 14++[middle])

theorem Start.hot (h : Start x) : Hot (frame x 1020) (-1032) [middle] := by
  have s := h.travel
  rw [(Balance.plain 14).1,(Balance.plain 14).2.1] at s
  exact s

theorem Start.first (h : Start x) : Balance.firstAt x 1020 := by
  constructor
  · rw [Balance.fires];exact h.hot.word
  intro t q
  by_cases l : t<68
  · rw [Balance.fires] at q
    have a := (h.approach t (by omega)).1
    exact False.elim (a.clear _ (by
      rw [width_append,(Balance.plain _).1];omega) (by omega) q)
  apply Nat.le_of_not_gt
  intro k
  have a := Balance.noMid h.wake (t:=t-68) (by omega)
  rw [←Ruler.add,show 68+(t-68)=t by omega,
    show (60:Int)-10*↑(14:Nat)-↑(t-68)= -12-↑t by omega] at a
  exact a ((Balance.fires x t).mp q)

private theorem vertical (k : Fin 7) :
    (table middle (42+k.val)).low.testBit (77-(42+k.val))=decide (k.val=3) := by
  decide +revert +kernel

theorem Start.seen (h : Start x) : Column.seen x 1062 := by
  intro k
  have z := k.isLt
  have p := Balance.common (show 42+k.val<68 by omega)
    (h.hot.strip (42+k.val) (by change _≤68;omega)).2
  have b := p (77-(42+k.val)) (by omega)
  rw [←Ruler.add,frame,
    show (-1032:Int)-↑(span middle)+↑(77-(42+k.val))+
      ↑(1020+(42+k.val))=(-13:Int) by rw [show span middle=78 by rfl];omega,
    vertical k,show 1020+(42+k.val)=1062+k.val by omega] at b
  exact b

theorem override (v : List Bool) (h : ¬CyclicBank.Stops (CyclicBank.beginTape v)) :
    let t := contact (encode v).length
    let x := run (code.row v) t
    let y := CyclicBank.edit x 149
    x 149=false ∧ (∀ u, ¬Balance.detector.fires (run (code.row v) u)) ∧
    (∀ u, ¬Column.seen (code.row v) u) ∧
    Balance.firstAt y 1020 ∧ Column.seen y 1062 := by
  have a : 0<high (encode v) := Nat.pos_of_ne_zero fun e => h ((stops v).mpr e)
  rw [encoded]
  obtain ⟨b,c⟩ := (idle a).trigger
  exact ⟨b,quiet a,Column.silent a,Start.first c,Start.seen c⟩

end Rule30.CyclicScan
