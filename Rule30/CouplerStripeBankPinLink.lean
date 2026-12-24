import Rule30.CouplerStripeBankPinPhase

/-! A gap of 2t−1 blanks presents the live target bit, followed by its control, to the next receiver. This is the same Rule 30 orbit in translated coordinates. -/
namespace Rule30.WriteChain.Bank
open Duplex (Bits Code First date)
open Rule30.Coupler
open Coupler.Stripe (ray Tail)
set_option Elab.async false
set_option maxRecDepth 4300
set_option maxHeartbeats 950000

namespace Pin

def shift (t : Nat) : Int := -2*↑(t+1:Nat)
def gap (x : Row) (t : Nat) := x (10+shift t)=true ∧ ∀j,10+shift t<j → j<8 → x j=false
def across (x : Row) (t : Nat) := Stripe.offset x (shift t)
def after (x : Row) (t : Nat) := ray (across x t) (t+1)

variable {x : Row} {t w : Nat}

theorem plane (g : gap x t) : Plane (across x t) t (x 8) (x 9) := by
  refine ⟨g.1,?_,?_,?_⟩
  · intro i l u
    exact g.2 _ (by omega) (by unfold shift;omega)
  · rw [across,Stripe.offset,show (10+2*↑t:Int)+shift t=8 by unfold shift;omega]
  · rw [across,Stripe.offset,show (11+2*↑t:Int)+shift t=9 by unfold shift;omega]

theorem runAt (x : Row) (u t j : Nat) (i : Int) :
    ray (across (ray x u) t) j i=ray x (u+j) (i+shift t) := by
  rw [Stripe.rayAdd,across,ray,ray,Stripe.offsetRun]
  simp only [Stripe.offset]
  congr 1;omega

theorem contact (g : gap x t) (l : 0<t) (h : Aligned (across x t) t w)
    (i : Int) (z : range w i) :
    after x t i=replaceAt (across x t) (x 8) i := complete (plane g) l h _ z

theorem prior (g : gap x t) (l : 0<t) (j : Nat) (u : j≤t) :
    ray (across x t) j 11=true ↔ j=t ∧ (x 8 || x 9)=true :=
  signal (plane g) l _ u

theorem usePair (g : gap x (2*t+1)) :
    let v := across x (2*t+1)
    let u := after x (2*t+1)
    u 9=v 9 ∧ u 8=(v 8 ^^ (x 8 && v 9)) := by
  have h := contact g (by omega) (pair _ t)
  exact ⟨h 9 (by unfold range;omega),h 8 (by unfold range;omega)⟩

end Pin

end Rule30.WriteChain.Bank
