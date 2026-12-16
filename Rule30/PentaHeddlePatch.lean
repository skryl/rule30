import Rule30.PentaHeddleCausal

/-! The sender consists of 110b following a blank interval. Every
part of the receiver west of the packet is independent of b. -/
namespace Rule30.Penta.Heddle
open Rotor.Front.Pair.Compass.Queue.Flare
set_option Elab.async false

theorem west (b : Bool) (n : Nat) (i : Int) (l : i<13) : row b n i=bit (38+i) := by
  have h := (Pin.ready (span n)).exterior (port b n) (Nat.zero_le _) i l
  rw [run,show 51+39*↑(0:Nat)+(i-13)=38+i by omega] at h
  exact h

theorem east (b : Bool) (n : Nat) (i : Int) (l : launch n-2*(span n:Int)≤i) :
    row b n i=if i=launch n then b else decide (i=launch n-3 ∨ i=launch n-2) := by
  rw [row,exposed n i l,seed]
  simp only [show (i-launch n= -3)=(i=launch n-3) by apply propext;omega,
    show (i-launch n= -2)=(i=launch n-2) by apply propext;omega]

theorem marker (b : Bool) (n : Nat) (l : 0<n) :
    row b n (launch n-3)=true ∧ row b n (launch n-2)=true ∧
    row b n (launch n-1)=false ∧ row b n (launch n)=b := by
  rw [east _ _ _ (by unfold span;omega),east _ _ _ (by unfold span;omega),
    east _ _ _ (by unfold span;omega),east _ _ _ (by unfold span;omega)]
  simp <;> omega

end Rule30.Penta.Heddle
