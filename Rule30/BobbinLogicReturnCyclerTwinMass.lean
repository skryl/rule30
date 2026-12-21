import Rule30.BobbinLogicReturnCyclerTwinProbe

/-! Every charged five-to-one divider has strictly positive mass
divisible by five. One sweep cannot suffice. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Return.Cycler.Twin.Duo.Cut
open Action (act below rep)
open Energy (mass)
open Affine (totalOf jump)
set_option Elab.async false

variable {p q : Digit} {s u : Tape}

theorem modMass (w : Tape) : (totalOf Affine.mass w).val=mass w%5 := by
  induction w with
  | nil => rfl
  | cons d w ih =>
    rw [totalOf,mass]
    change ((Affine.mass d).val+(totalOf Affine.mass w).val)%5=_
    rw [ih,Nat.add_mod (put 0 d).length]
    exact congrArg (fun x => (x+mass w%5)%5)
      ((show ∀i : Digit,(Affine.mass i).val=(put 0 i).length%5 by decide) d)

theorem delta (w : Tape) : (send 0 w).write=totalOf jump w := by
  rw [Affine.endAt]; exact (show ∀i : Digit,0+i=i by decide) _

theorem positive (h : Active 5 (p::s) u) : 0<mass u := by
  have v := h.2.2
  have k : u≠[] := by
    intro e
    have i := h.1
    rw [e,Action.none] at i
    contradiction
  apply Nat.pos_of_ne_zero
  intro e
  have j : mass (rep u 5)=0 := by rw [mass.repEq,e,Nat.mul_zero]
  have d : (send p (rep u 5)).ones=[] := Energy.dead j p
  rw [below,d,(Drift.Sends.empty _).2] at v
  exact k v.symm

theorem longer (h : Active 5 (p::s) u) (e : (send 0 u).write≠0) : s≠[] := by
  intro k
  subst s
  have v : (send p (rep u 5)).ones=u := h.2.2
  have j := Affine.balanced p u
  rw [v] at j
  have t := Affine.neutral p u j
  rw [v,←delta] at t
  exact e t

theorem divisible (h : Active 5 (p::s) u) (e : (send 0 u).write≠0) : 5 ∣ mass u := by
  have d := longer h e
  cases s with
  | nil => contradiction
  | cons q s =>
    have r := h.2.1
    rw [act,act,List.cons.injEq,List.cons.injEq,Affine.endAt q,
      Affine.turnsFive,(Affine.sumFive p _ u).2,←delta,if_neg e] at r
    have j := (show ∀p x : Digit,p+x=p → x=0 by decide) _ _ r.2.1
    apply Nat.dvd_of_mod_eq_zero
    rw [←modMass,j]
    rfl

end Rule30.ForwardLoom.Bobbin.Fifo.Return.Cycler.Twin.Duo.Cut
