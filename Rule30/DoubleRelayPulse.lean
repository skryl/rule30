import Rule30.DoubleRelayWireHead
import Rule30.DoubleTapeSeal

/-! Four cells shared by all signed digits and the final key.
A fifth bit distinguishes a key from a data digit. -/
namespace Rule30.Two.Feedback.Five.Watch.Wire.Pulse
open Rotor.Front Ruler Routing.Op
open OutPort (Digit Armed)
set_option Elab.async false


open Rotor.Front.Pair.Compass.Queue.Flare

def flash (x : Row) (j : Int) :=
  (!x (j-14)) && (!x (j-5)) && x (j-4) && (!x (j-1))
def finish (x : Row) (j : Int) := !x (j-16)

def tag (k : Fin 3) := [60679,60695,9937][k.val]!
def code (d : Digit) : Fin 3 := ⟨d.val%2,by omega⟩

variable {x y : Row} {m : Nat} {ds : Tape} {d : Digit} {q : Bool}

theorem digit (h : Armed x (d::ds) y) : Fits x (-22) 22 (OutPort.word d) := by
  have a := (readied (OutPort.safe d) (y:=OutPort.shield (OutPort.tape ds y)) h.base).1
  exact fun i l => (a i l).symm

theorem short (h : Armed x (d::ds) y) : Fits x (-17) 17 (tag (code d)) := by
  have w (a : Digit) (i : Fin 17) :
      (OutPort.word a).testBit (5+i.val)=(tag (code a)).testBit i.val := by
    decide +revert +kernel
  intro i l
  rw [show (-17:Int)+i= -22+↑(5+i:Nat) by omega,digit h _ (by omega)]
  exact w _ ⟨i,l⟩

theorem key (h : Armed x [] (target m)) : Fits x (-17) 17 (tag 2) := by
  intro i l
  rw [h.base _ (by omega),OutPort.tape,target,Window.target,Key.stencil,Window.pin,Key.tap,
    if_neg (by omega),show (-17:Int)+i+(Key.address (Window.index (horizon m))+17)-
      Key.address (Window.index (horizon m))=i by omega,show (i:Int).toNat=i by omega]
  rfl

theorem field (h : Armed x ds (target m)) :
    ∃ k, Fits x (-17) 17 (tag k) ∧ decide (k=2)=ds.isEmpty := by
  cases ds with
  | nil => exact ⟨2,key h,rfl⟩
  | cons a ds =>
    exact ⟨code a,short h,(show ∀ b,decide (code b=2)=false by decide) a⟩

theorem lit {k : Fin 3} (h : Fits x (-17) 17 (tag k)) :
    flash x 0=true ∧ finish x 0=decide (k=2) := by
  change ((!x (-17+↑(3:Nat))) && (!x (-17+↑(12:Nat))) &&
    x (-17+↑(13:Nat)) && (!x (-17+↑(16:Nat))))=true ∧ (!x (-17+↑(1:Nat)))=_
  rw [h _ (by decide),h _ (by decide),h _ (by decide),h _ (by decide),h _ (by decide)]
  clear h
  revert k
  decide +kernel

end Rule30.Two.Feedback.Five.Watch.Wire.Pulse
