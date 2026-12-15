import Rule30.CompassBellCrestFiveRelease

namespace Rule30.HiddenTile.Difference.Pivot.Five.Tail
open Stock (Supply)
open Restart (Bits)

theorem reverse {x : Row} {j : Int} (p : Supply x j false .b) :
    Supply (Stock.flip x (j+4)) j false .a := by
  refine ⟨?_,?_,?_⟩
  · intro i hi
    rw [Stock.flip,p.1 i hi]
    simp only [show (j+↑i=j+4)=(i=4) by apply propext;omega]
    have g : ∀i : Fin 5,(if i.val=4 then !(word .b).testBit i.val
        else (word .b).testBit i.val)=(word .a).testBit i.val := by decide
    exact g ⟨i,hi⟩
  · intro i hi
    rw [Stock.flip,if_neg (by omega),p.2.1 i hi]
  intro i hi
  rw [Stock.flip,Stock.flip,if_neg (by omega),if_neg (by omega),p.2.2 _ hi]

theorem alternate (f : Formula) (w : Bits) (n : Nat) :
    let y := run ((code f).row w) (13*f.program.length+65*n+39)
    let j : Int := -30*↑n-18
    y (j+4)=f.eval w ∧
      Supply (Stock.flip y (j+4)) j false (if f.eval w then .a else .b) := by
  have h := (result f w n).forever 3
  rw [←run_add,show 13*3=39 by decide,show -30*↑n-6*↑(3:Nat)= -30*↑n-18 by omega] at h
  dsimp only
  cases e : f.eval w
  · rw [e] at h
    have p : Supply _ _ false .a := h
    exact ⟨(p.1 4 (by decide)).trans (by decide),p.switch⟩
  rw [e] at h
  have p : Supply _ _ false .b := h
  exact ⟨(p.1 4 (by decide)).trans (by decide),reverse p⟩

theorem switched (f : Formula) (w : Bits) (n k : Nat) :
    let y := run ((code f).row w) (13*f.program.length+65*n+39)
    let j : Int := -30*↑n-18
    let z := Stock.flip y (j+4)
    run z (26+65*k) (j-12-30*↑k)=(!f.eval w) := by
  have h := (alternate f w n).2.forever 2
  have g := h.forever (5*k)
  rw [←run_add,Stock.cycle,show 13*(5*k)=65*k by omega,
    show -30*↑n-18-6*↑(2:Nat)-6*↑(5*k)= -30*↑n-18-12-30*↑k by omega] at g
  have e := g.1 0 (by decide)
  rw [Int.natCast_zero,Int.add_zero] at e
  exact e.trans (by cases f.eval w <;> rfl)

end Rule30.HiddenTile.Difference.Pivot.Five.Tail
