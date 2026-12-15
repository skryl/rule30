import Rule30.CompassBellCrestBorrowTag
import Rule30.HiddenTileBufferCode

namespace Rule30.HiddenTile.Buffer
open Restart (Bits base install installed)
open HistoryTag (cap attach)

variable (commands : Bits → List Command) (w : Bits)

theorem capCode :
    cap (code commands) w = origin (margin (commands w).length) (commands w).length+26 := by
  simp only [cap,code,install,List.length_ofFn]
  unfold origin center base
  omega

theorem tagSize : ((attach (code commands)).data w).length =
    1669+260927*(commands w).length+2*w.length+2 := by
  have p := capCode commands w
  have q := (bounds commands w).2
  have g : 0 ≤ cap (code commands) w := by rw [p];unfold origin center;omega
  rw [HistoryTag.extent,HistoryTag.tip]
  unfold cap at *
  omega

theorem tagged :
    State ((attach (code commands)).row w) (margin (commands w).length) false (commands w) := by
  have h := installed
    (size:=fun w => amount (margin (commands w).length) (commands w).length)
    (endAt:=fun w => origin (margin (commands w).length) (commands w).length+26)
    (row:=fun w => board (commands w)) (w:=w) (outer (commands w))
  change ∀ i, i<origin (margin (commands w).length) (commands w).length+26 →
    (code commands).row w i=board (commands w) i at h
  have g (i : Int) (b : i<origin (margin (commands w).length) (commands w).length+26) :
      (attach (code commands)).row w i=board (commands w) i :=
    (HistoryTag.below _ _ (by rw [capCode];exact b)).trans (h i b)
  constructor
  · refine ⟨fun t l => False.elim (Nat.not_lt_zero _ l),?_⟩
    rw [show wait false=0 by decide,Ruler.origin]
    refine ⟨0,by decide,?_⟩
    rw [show Pace.seam.width 0=26 by decide,show Pace.seam.value 0=0x2ad4 by decide]
    intro i hi
    rw [g _ (by omega),board]
    let j := origin (margin (commands w).length) (commands w).length
    rw [if_neg (by omega),show (j+↑i-j).toNat=i by omega]
  intro i hi
  rw [g _ (by omega),board]
  rw [if_pos hi]

end Rule30.HiddenTile.Buffer
