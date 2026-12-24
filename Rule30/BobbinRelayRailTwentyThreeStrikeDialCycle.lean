import Rule30.BobbinRelayRailTwentyThreeStrikeDialPins

/-! Every pair of 46-tick cycles cancels the target's dependence on the data. At the last exit the control changes and the two-input gate switches behavior. -/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Strike
open RingScan Carry Shadow.Control Counter Fifteen Fifteen.Branch.Pick
open Fifteen.Branch.Pick.Short.Growth Fifteen.Branch.Pick.Short
open Ruler (frame)
set_option Elab.async false
set_option maxRecDepth 4300
set_option maxHeartbeats 950000

namespace Dial
variable {n t u j : Nat} {y : Row}

theorem twice (h : Timed n y) (s : Bool) (t u : Nat) (l : t+46+u≤width n) :
    let x := blank n y s
    (response x (t+46+u) ^^ response x (t+u)) =
      (response x (t+46) ^^ response x t) := by
  dsimp only
  induction u with
  | zero => rfl
  | succ u ih =>
    have q : atPin (blank n y s) (t+46+u)=atPin (blank n y s) (t+u) := by
      rw [show t+46+u=t+u+46 by omega]
      exact h.again s false false _ (by omega)
    rw [←Nat.add_assoc,←Nat.add_assoc,response,response _ (t+u+1),q]
    rw [show ∀a b c : Bool, ((a ^^ c) ^^ (b ^^ c)) = (a ^^ b) by decide]
    exact ih (by omega)

theorem vanish (h : Timed n y) (s : Bool) (j : Nat) (l : j≤n) :
    response (blank n y s) (width j)=false := by
  induction j with
  | zero => rfl
  | succ j ih =>
    have z : width (j+1) = width j+46+46 := by unfold width;omega
    have p := twice h s (width j) 46 (by unfold width;omega)
    dsimp only at p
    have e : ∀a b c : Bool, (a ^^ b) = (b ^^ c) → a=c := by decide
    rw [z,e _ _ _ p,ih (by omega)]

theorem stay (h : Timed n y) (s a b : Bool) (j : Nat) (l : j<n) :
    atPin (row n y s a b) (width j)=s := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [show width (j+1)=width j+46+46 by unfold width;omega,
      h.again _ _ _ _ (by unfold width;omega),h.again _ _ _ _ (by unfold width;omega)]
    exact ih (by omega)

theorem clean (h : Timed n y) (s a b : Bool) (j : Nat) (l : j≤n) :
    target (row n y s a b) (width j) = (target (blank n y s) (width j) ^^ b) := by
  rw [sensitivity,vanish h s j l]
  simp

end Dial

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Strike
