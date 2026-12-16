import Rule30.CyclicScanGateRow

/-! The long scan cannot produce a false marker in the unprocessed
stock. For the remaining 162 ticks the shared inverse is covered by
the Register history check, independently of the live survival bit. -/
namespace Rule30.CyclicScan.Gate
open HiddenTile HiddenTile.Pace HiddenTile.Pace.Piece
open Ruler (frame)
open Register (detector drive tape)
set_option Elab.async false

variable {w : Input} {b c d : Bool} {t : Nat}

theorem early (h : t<write w.length-161) :
    ¬detector.fires (run (row w b c d) t) := by
  obtain ⟨e,a,_,_⟩ := size w
  obtain ⟨j,p,bs,z,l,f,_⟩ := (ready w).slice t (by unfold write at h;omega)
  intro bad
  rw [Register.fires] at bad
  apply z.clear (-15-↑t)
  · rw [width_append,show width [middle]=78 by decide]
    unfold lip at e;omega
  · unfold lip write at e;omega
  have u : ∀ i : Fin 13, Register.mark.testBit (32+i.val)=mark.testBit i.val := by
    decide +kernel
  intro i hi
  rw [show (-15:Int)-↑t+↑i= -162-↑t+↑i+147 by omega,
    ←above w b c d _ _ (by unfold lip;omega),frame,
    show (-162:Int)-↑t+↑i+↑t= -194+↑(32+i) by omega,bad _ (by omega)]
  exact u ⟨i,hi⟩

theorem near (lo : write w.length-161≤t) (hi : t≤write w.length) :
    ¬detector.fires (run (row w b c d) t) := by
  let J := write w.length
  have a : 161≤J := by unfold J write stage;omega
  have f := Register.history (t:=J-161) (by unfold J write stage;omega)
    (Register.checked b c d)
  obtain ⟨u,g,q⟩ := f.2 (J-t) (by unfold J;omega)
  rw [show J-161+161-(J-t)=t by unfold J at *;omega] at g
  intro bad
  rw [Register.fires] at bad
  apply q
  intro i
  let j := 193-(J-t)-i.val
  have z := Sweep.trace (lower w b c d) (clocked w b c d)
    t (J-t) (by unfold J;omega) j (by unfold j J write at *;omega)
  have m := bad i.val (by omega)
  rw [frame,show -(↑(write w.length):Int)-↑j-1+↑t= -194+↑i.val by unfold j J;omega,
    g _ (by unfold j;omega),show 194-j-1=J-t+i.val by unfold j J;omega,m] at z
  exact z.symm

theorem before (h : t≤write w.length) : ¬detector.fires (run (row w b c d) t) := by
  by_cases e : t<write w.length-161
  · exact early e
  exact near (by omega) h

end Rule30.CyclicScan.Gate
