import Rule30.TwoFeedbackRearGate

/-!
A fixed left profile supplies the same physical NAND word at every
return. Its bit at any finite depth is obtained from a finite
number of gate loads, regardless of both operands.
-/
namespace Rule30.Two.Feedback.Control.Rear
open Recurrent Recurrent.Line Routing.Op

set_option maxRecDepth 3000 in
theorem preserve {x y : Row} {n : Nat} (p : Pins x n y) : Pins (gate x) (5890+n) (gate y) := by
  have e := Pad.preserve_clock (Dense.pins Read.safe (Pad.preserve_clock p 174)) 8
  rw [show Read.codes.length=128 by decide,
    show 19*8+(19*128+(19*174+n))=5890+n by omega] at e
  exact e

def partialTape : Nat → Row
  | 0 => ground
  | n+1 => gate (partialTape n)

def tape : Row := fun i => partialTape ((-i).toNat/5890+1) i

private theorem stable {n m : Nat} (h : n≤m) :
    Pins (partialTape n) (5890*n) (partialTape m) := by
  induction n generalizing m with
  | zero =>
    intro i lo hi
    omega
  | succ n ih =>
    cases m with
    | zero => omega
    | succ m =>
      rw [Nat.mul_succ,Nat.add_comm (5890*n) 5890]
      simp only [partialTape]
      exact preserve (ih (m:=m) (by omega))

theorem prefix_eq (n : Nat) : Pins (partialTape n) (5890*n) tape := by
  intro i lo hi
  unfold tape
  rcases Nat.le_total n ((-i).toNat/5890+1) with e|e
  · exact stable e i lo hi
  exact (stable e i (by omega) hi).symm

theorem fixed : LeftEq tape (gate tape) := by
  intro i hi
  let n := (-i).toNat
  have d : -↑(5890*(n+1):Nat)≤i := by unfold n;omega
  have a := prefix_eq (n+1) i d hi
  rw [partialTape] at a
  exact a.symm.trans (preserve (prefix_eq n) i (by unfold n;omega) hi)

theorem Twin.again {x : Row} {b c : Bool} (a : Twin x tape b c) :
    Twin (frame x 310) tape (!(b && c)) (!(b && c)) := by
  have g : Twin x (gate tape) b c := ⟨a.base.trans fixed,a.data⟩
  exact g.nand

end Rule30.Two.Feedback.Control.Rear
