import Rule30.DoubleTapeRemoteBeatShort

/-! Every possible five readings occur at site 8 by tick 104 on every
legal installation. Every four-cell word also occurs at sites 6 through 9. -/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape.Remote.Beat
open Ruler Routing.Op Two.Feedback.Control
set_option Elab.async false


private def phase5 (w : Fin 32) : Fin 101 :=
  [9,68,31,44,17,2,3,18,7,23,11,6,24,60,46,8,4,41,12,13,33,1,49,40,14,22,26,50,32,36,5,0][w.val]!

private def phase4 (w : Fin 16) : Fin 101 :=
  [31,2,9,1,4,6,14,0,3,10,5,15,33,13,19,20][w.val]!

private theorem all5 (w : Fin 32) :
    ∀ i : Fin 5,bit (↑(phase5 w).val+10*↑i.val)=w.val.testBit i.val := by
  decide +revert +kernel

private theorem all4 (w : Fin 16) :
    ∀ i : Fin 4,bit (↑(phase4 w).val+↑i.val)=w.val.testBit i.val := by
  decide +revert +kernel

variable {x : Row} {T m t : Nat} {q : Bool}

theorem start (h : Terminal x T q) (large : index T≤m) (v : Nat) (l : v≤104)
    (i : Fin 5) : run (column x m) v i.val=bit (phaseAt T m+10*↑v+↑i.val) := by
  by_cases a : v<T+78
  · exact before h large a i
  obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt a)
  rw [late,shift]
  have r : 20≤m := by unfold index at large;omega
  have w (z : Row) (f : Lane .left z 0 0) : run z u (↑i.val+offset m)=
      bit (95+offset m+10*↑u+↑i.val) := by
    rw [west_low (m:=m-1) f (by omega) _ (by unfold offset;omega)]
    exact bit.same (by omega)
  have g := h.lane
  cases q
  · rw [w _ g]
    apply bit.same;unfold phaseAt site origin offset;omega
  rw [east (m:=m) g (by omega) u i]
  apply bit.same;unfold phaseAt site origin offset;omega

private theorem solve (p j : Int) : ∃ t : Nat,t<101 ∧ (p+10*↑t)%101=j%101 := by
  exact ⟨((91*(j-p))%101).toNat,by omega,by omega⟩

theorem temporal (h : Terminal x T q) (large : index T≤m) (w : Fin 32) :
    ∃ t : Nat,t<101 ∧ ∀ i : Fin 5, run (shift x (site m)) (t+i.val) 8=w.val.testBit i.val := by
  have d := all5 w
  obtain ⟨t,l,c⟩ := solve (phaseAt T m+2) (phase5 w).val
  refine ⟨t,l,fun i => ?_⟩
  have z := start h large (t+i.val) (by omega) 2
  rw [column,translated,shift] at z
  dsimp at z
  rw [translated,shift,show 8+site m=2+(site m+6) by omega,z,←d i]
  apply bit.same
  omega

theorem spatial4 (h : Terminal x T q) (large : index T≤m) (w : Fin 16) :
    ∃ t : Nat,t<101 ∧ ∀ i : Fin 4, run (shift x (site m)) t (6+i.val)=w.val.testBit i.val := by
  have d := all4 w
  obtain ⟨t,l,c⟩ := solve (phaseAt T m) (phase4 w).val
  refine ⟨t,l,fun i => ?_⟩
  have z := start h large t (by omega) ⟨i.val,by omega⟩
  rw [column,translated,shift] at z
  dsimp only at z
  rw [translated,shift,show 6+i.val+site m=i.val+(site m+6) by omega,z,←d i]
  apply bit.same
  omega

end Rule30.Rotor.Front.Pair.Compass.DoubleTape.Remote.Beat
