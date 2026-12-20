import Rule30.LampStopBorrowToggleBack

/-! A single generated cell selects either output word. The other
eight bits of the local neighborhood remain untouched. The entire
western continuation is preserved. -/
namespace Rule30.LampStop.Borrow.Toggle
open HiddenTile (Strip)
set_option Elab.async false
set_option maxHeartbeats 2000000
set_option maxRecDepth 3600

namespace Contact
open HiddenTile.Relay (put)
variable {s : Bool} {x y : Row}

def pairStep (v : Nat → Bool) (i : Nat) := localRule (v i) (v (i+1)) (v (i+2))

theorem forward (v : Nat → Bool) (t : Nat) (j : Int)
    (h : ∀i : Nat,i<9 → run x t (j+↑i)=v i) (i : Nat) (l : i<7) :
    run x (t+1) (j+1+↑i)=pairStep v i := by
  rw [pairStep,run,Rule30.step,←h i (by omega),←h (i+1) (by omega),←h (i+2) (by omega),
    show j+1+↑i-1=j+↑i by omega,show j+1+↑i+1=j+↑(i+2:Nat) by omega,
    show j+1+↑i=j+↑(i+1:Nat) by omega]

theorem change (h : Strip (run x 2) (-23) 24 (pulse true s 1).bits) (b : Bool) :
    ∀i : Nat,i<9 → put x (-10) b (-14+↑i)=pattern b (x (-7)) i := by
  intro i l
  rw [put,forced h i l]
  have e : ∀n : Fin 9, (if n.val=4 then b else pattern s (x (-7)) n.val)=
      pattern b (x (-7)) n.val := by
    exact (by decide : ∀b s z,∀n : Fin 9,(if n.val=4 then b else pattern s z n.val)=
      pattern b z n.val) b s (x (-7))
  simp only [show (-14+(↑i:Int)= -10)=(i=4) by apply propext;omega]
  exact e ⟨i,l⟩

theorem center (h : Strip (run x 2) (-23) 24 (pulse true s 1).bits)
    (b : Bool) (i : Nat) (l : i<5) :
    run (put x (-10) b) 2 (-12+↑i)=(pulse true b 1).bits.testBit (11+i) := by
  have e := forward (x:=put x (-10) b) (pattern b (x (-7))) 0 (-14) (change h b)
  rw [show (2:Nat)=1+1 by rfl,run,Rule30.step,
    show -12+↑i-1=(-14:Int)+1+↑i by omega,
    show -12+↑i+1=(-14:Int)+1+↑(i+2:Nat) by omega,
    show -12+↑i=(-14:Int)+1+↑(i+1:Nat) by omega]
  rw [e i (by omega),e (i+1) (by omega),e (i+2) (by omega)]
  exact (by decide +kernel : ∀b z,∀i : Fin 5,
    pairStep (pairStep (pattern b z)) i.val=(pulse true b 1).bits.testBit (11+i.val))
    b (x (-7)) ⟨i,l⟩

theorem outer (x : Row) (b : Bool) (i : Int) (l : i< -12 ∨ -8<i) :
    run (put x (-10) b) 2 i=run x 2 i := by
  have a (j : Int) (p : j< -11 ∨ -9<j) :
      run (put x (-10) b) 1 j=run x 1 j := by
    change localRule _ _ _=localRule _ _ _
    simp only [run,put,if_neg (show j-1≠ -10 by omega),if_neg (show j≠ -10 by omega),
      if_neg (show j+1≠ -10 by omega)]
  change Rule30.step (run (put x (-10) b) 1) i=Rule30.step (run x 1) i
  rw [Rule30.step,Rule30.step,
    a (i-1) (by omega),a i (by omega),a (i+1) (by omega)]

theorem unchanged : ∀s b,∀i : Fin 24, i.val<11 ∨ 15<i.val →
    (pulse true s 1).bits.testBit i.val=(pulse true b 1).bits.testBit i.val := by
  decide +kernel

theorem switched (h : Strip (run x 2) (-23) 24 (pulse true s 1).bits) (b : Bool) :
    Strip (run (put x (-10) b) 2) (-23) 24 (pulse true b 1).bits := by
  intro i l
  by_cases z : i<11 ∨ 15<i
  · rw [outer x b _ (by omega),h i l]
    exact unchanged s b ⟨i,l⟩ z
  rw [show -23+↑i=(-12:Int)+↑(i-11:Nat) by omega,center h b (i-11) (by omega),
    show 11+(i-11)=i by omega]

theorem replace (h : Fits (run x 2) (face (pulse true s 1) y)) (b : Bool) :
    Fits (run (put x (-10) b) 2) (face (pulse true b 1) y) := by
  have u : Strip (run x 2) (-23) 24 (pulse true s 1).bits := by
    intro i l
    rw [h _ (by omega)]
    exact face_sites _ _ _ l
  intro i l
  by_cases a : i< -23
  · rw [outer x b i (by omega),h _ l,face,face,if_pos a,if_pos a]
  rw [near (w:=pulse true b 1) (switched u b) (by omega) l,face,if_neg a,if_pos l]

end Contact
end Rule30.LampStop.Borrow.Toggle
