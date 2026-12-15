import Rule30.DoubleTapeRemoteBeatTip

/-! The final six readings 011101 first appear 31 ticks before the
previous 64-site receiver. No period or tape length is supplied. -/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape.Remote.Beat
open Ruler Routing.Op Two.Feedback.Control
set_option Elab.async false


def six (y : Row) (t : Nat) := 5≤t ∧ ∀ i : Fin 6,run y (t-5+i.val) 8=(46:Nat).testBit i.val
def listen (z : Row) (t : Nat) := 5≤t ∧ ∀ i : Fin 6,run z (t-5+i.val) 2=(46:Nat).testBit i.val

theorem align (x : Row) (m t : Nat) : six (shift x (site m)) t ↔ listen (column x m) t := by
  simp only [six,listen,column,translated,shift,show 2+(site m+6)=8+site m by omega]

private theorem cold (u : Fin 101) :
    ¬∀ i : Fin 6,bit (↑u.val+10*↑i.val)=(46:Nat).testBit i.val := by
  decide +revert +kernel

variable {x : Row} {T m t : Nat} {q : Bool}

theorem absent (h : Terminal x T q) (large : index T≤m) (l : q=false → t<date T m-41) :
    ¬listen (column x m) t := by
  have g (v : Nat) (b : v≤t) :
      run (column x m) v 2=bit (phaseAt T m+10*↑v+2) := by
    by_cases a : v<T+78
    · exact before h large a 2
    cases q
    · have u := l rfl
      rw [exact h large (by omega),if_pos (by omega)]
    obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt a)
    rw [late,shift]
    refine (east (m:=m) h.lane (by unfold index at large;omega) u 2).trans ?_
    apply bit.same
    unfold phaseAt site origin offset
    dsimp
    omega
  intro f
  have e := f.1
  let p := phaseAt T m+10*↑(t-5:Nat)+2
  apply cold ⟨(p%101).toNat,by omega⟩
  intro i
  rw [←f.2 i,g _ (by omega)]
  apply bit.same
  dsimp [p]
  omega

private theorem history (h : Terminal x T false) (large : index T≤m) (i : Fin 16) :
    run (column x m) (date T m-46+i.val) 2=(47860:Nat).testBit i.val := by
  rw [exact h large (by unfold date;omega)]
  split
  · rw [bit.same (i:=phaseAt T m+10*↑(date T m-46+i.val:Nat)+2)
      (j:=47+10*↑i.val) (by unfold phaseAt site origin date;omega)]
    exact (show ∀ k : Fin 5,bit (47+10*↑k.val)=(47860:Nat).testBit k.val by
      decide +kernel) ⟨i.val,by unfold date at *;omega⟩
  rw [tip,show date T m-46+i.val-(date T m-41)+5=i.val by unfold date at *;omega]

theorem finish (h : Terminal x T false) (large : index T≤m) (a : date T m-41≤t)
    (b : t≤date T m-31) : listen (column x m) t ↔ t=date T m-31 := by
  let k := t-(date T m-41)
  have u : k<11 := by unfold k;unfold date at *;omega
  have r (i : Fin 6) : run (column x m) (t-5+i.val) 2=(47860:Nat).testBit (k+i.val) := by
    have z := history h large ⟨k+i.val,by omega⟩
    dsimp only at z
    rwa [show date T m-46+(k+i.val)=t-5+i.val by unfold k;unfold date at *;omega] at z
  have p : 5≤t := by unfold date at *;omega
  have g : ∀ j : Fin 11, (∀ i : Fin 6,(47860:Nat).testBit (j.val+i.val)=(46:Nat).testBit i.val)
      ↔ j.val=10 := by decide +kernel
  simp only [listen,p,true_and,r]
  exact (g ⟨k,u⟩).trans (by dsimp [k];unfold date at *;omega)

end Rule30.Rotor.Front.Pair.Compass.DoubleTape.Remote.Beat
