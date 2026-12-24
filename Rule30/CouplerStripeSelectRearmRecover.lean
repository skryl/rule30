import Rule30.CouplerStripeSelectRearmSync

/-! A periodic western half-line in the desired image
requires only a finite change of the initial row. -/
namespace Rule30.WriteChain.Select.Rearm
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

open Carrier (Agree)
open Switch.Register (right)

theorem earlier (x : Row) (f : Bool) (t : Nat) (a : Int)
    (h : Agree a (right x (t+1)) (right (ground f) (t+1))) :
    Agree (a-13) (right x t) (right (ground f) t) := by
  intro i l
  let j := i+14*↑(t+1:Nat)
  have e : ∀k : Nat,k<14 →
      right (right (ground f) t) 1 (i+↑k)=ground f (j+↑k) := by
    intro k _
    rw [←Switch.Register.add,motion,show i+↑k+14*↑(t+1:Nat)=j+↑k by unfold j;omega]
  have d : ∀k : Nat,k<14 →
      right (right x t) 1 (i+↑k)=ground f (j+↑k) := by
    intro k u
    rw [←e k u,←Switch.Register.add,←Switch.Register.add,h _ (by omega)]
  exact congrArg Prod.fst ((forced _ _ _ _ d).trans (forced _ _ _ _ e).symm)

theorem recover (x : Row) (f : Bool) (t : Nat) (a : Int)
    (h : Agree a (right x t) (right (ground f) t)) :
    Agree (a-13*↑t) x (ground f) := by
  induction t generalizing a with
  | zero => rw [Switch.Register.start,Switch.Register.start] at h;simpa
  | succ t ih =>
    have g := ih _ (earlier _ _ _ _ h)
    rwa [show a-13-13*↑t=a-13*↑(t+1:Nat) by omega] at g

end Rule30.WriteChain.Select.Rearm
