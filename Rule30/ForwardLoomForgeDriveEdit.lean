import Rule30.ForwardLoomForgeDriveRecord

/-! The carried high bit itself can be turned off at phases 16,
33, 50 and 67. The whole resulting row is a normal execution of
the input with this record suppressed. -/
namespace Rule30.ForwardLoom.Forge.Drive

def beat (k m : Nat) := period*k+(16+17*m)
def pin (p : Int) (f : Bool) (m : Nat) := tip p f-51+↑(17*m:Nat)
def idBit (f : Bool) := if f then 177 else 241
def blanked (f : Bool) : Block := if f then 5 else 0
def full (f : Bool) : Block := if f then 6 else 1

set_option maxRecDepth 3000 in
private theorem bits : ∀ f,∀ j : Fin 272,
    (clock (blanked f) 16).testBit j.val=
      if j.val=idBit f then false else (clock (full f) 16).testBit j.val := by
  decide +kernel

private theorem swap {s : Line} {k : Nat} {p : Int} {f : Bool}
    (h : s (↑k-p)=full f) (m : Nat) :
    set (run (row s) (beat k m)) (pin p f m) false=
      run (row (replace s (↑k-p) (blanked f))) (beat k m) := by
  have e : pin p f m=port p+(↑(idBit f)-244+↑(16+17*m:Nat)) := by
    cases f <;> simp [pin,tip,entrance,idBit] <;> omega
  have q : idBit f<272 := by cases f <;> decide
  have a : beat k m%17=16 := by unfold beat period;omega
  funext r
  rw [set]
  split
  · subst r
    rw [orbit,now,lane,e,
      show -((port p+(↑(idBit f)-244+↑(16+17*m:Nat))+244-↑(beat k m))/272)=↑k-p
        by unfold port beat period;omega,
      show ((port p+(↑(idBit f)-244+↑(16+17*m:Nat))+244-↑(beat k m))%272).toNat=idBit f
        by unfold port beat period;omega,
      replace,if_pos rfl,clock,a]
    have z := bits f ⟨_,q⟩
    rw [if_pos rfl] at z
    exact z.symm
  rw [orbit,orbit,now,now,lane,lane,replace]
  split
  · rename_i z
    rw [z,h,clock,clock,a]
    let j := ((r+244-↑(beat k m))%272).toNat
    have l : j<272 := by unfold j;omega
    have d : j≠idBit f := by
      unfold j
      unfold port beat period at *
      omega
    have u := bits f ⟨j,l⟩
    rw [if_neg d] at u
    exact u.symm
  rfl

variable {w : Word} {i k : Nat} {p : Int}
    (q : Unmarked w) (g : w[i]?=some true) (e : ↑k-p=↑w.length+↑i)

include q g e

theorem remove (m : Nat) :
    set (run (board w) (beat k m)) (pin p (odd w.length) m) false=
      run (board (w.set i false)) (beat k m) := by
  obtain ⟨l,_⟩ := List.getElem?_eq_some_iff.mp g
  have t : load w.length i false=blanked (odd w.length) := by
    have u := q i g
    simp [load,late,slot,blanked,odd,u,block,relay]
  rw [board,board,loaded_set l,←e,t]
  exact swap (f:=odd w.length) (stamp q g e) m

theorem cut_input :
    set (run (board w) (period*k+16)) (tip p (odd w.length)-51) false=
      run (board (w.set i false)) (period*k+16) := by
  simpa [beat,pin] using remove q g e 0

theorem cut_output :
    set (run (board w) (period*k+67)) (tip p (odd w.length)) false=
      run (board (w.set i false)) (period*k+67) := by
  have r := remove q g e 3
  rw [show pin p (odd w.length) 3=tip p (odd w.length) by unfold pin;omega] at r
  exact r

end Rule30.ForwardLoom.Forge.Drive
