import Rule30.BobbinLogicAffineFive
import Rule30.BobbinLogicSplit

/-! The action on three consecutive phase coordinates has exponent
twenty-five. Apply the bound again to successive sections. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Affine
open Action (act below rep)
open Drift (Sends)
set_option Elab.async false

theorem multiply {w s : Tape} (h : act w s=s) (k : Nat) :
    Sends s (rep w k) s (rep (below w s) k) :=
  Quotient.copies (show Sends s w s (below w s) from ⟨h,rfl⟩) _

theorem three (w : Tape) (p q r : Digit) :
    act (rep w 25) [p,q,r]=[p,q,r] := by
  let u := rep w 5
  let v := (send p u).ones
  have h : act u [p]=[p] := Action.rep.first _ _ _
  have a : Sends [p] (rep u 5) [p] (rep v 5) := multiply h 5
  have g : act (rep v 5) [q,r]=[q,r] := by
    rw [Action.rep.first]
    have d := neutral q v (balanced p w)
    change q::[(send r (send q (rep v 5)).ones).write] = _
    rw [endAt,d,show r+0=r by decide +revert]
  change act (rep w (5*5)) ([p]++[q,r])=_
  rw [Action.rep.mul,Action.extend,a.1,a.2,g];rfl

/-- The batch of twenty-five is already necessary on two phases. -/
theorem witness : act (rep [3,4] 5) [0,0] ≠ [0,0] := by decide +kernel

theorem triples (w s : Tape) (n : Nat) (h : s.length=3*n) :
    act (rep w (25^n)) s=s := by
  induction n generalizing w s with
  | zero =>
    have : s=[] := List.eq_nil_of_length_eq_zero h
    rw [this];rfl
  | succ n ih =>
    rw [Nat.mul_succ] at h
    match s with
    | [] | [_] | [_,_] => simp at h <;> omega
    | p::q::r::t =>
      have f := multiply (three w p q r) (25^n)
      change act _ ([p,q,r]++t)=_
      rw [Nat.pow_succ',Action.rep.mul,Action.extend,f.1,f.2,ih _ _ (by simp at h;omega)]
      rfl

theorem reach (w s : Tape) (a b : Nat) (h : s.length=3*a+b) :
    act (rep w (25^a*5^b)) s=s := by
  let x := s.take (3*a)
  let y := s.drop (3*a)
  have e : s=x++y := (List.take_append_drop _ _).symm
  have m := multiply (triples w x a (by rw [show x=_ from rfl,List.length_take,h];omega)) (5^b)
  have l : y.length=b := by rw [show y=_ from rfl,List.length_drop,h];omega
  rw [Action.rep.mul,e,Action.extend,m.1,m.2,Action.order _ _ b l]

theorem hidden (w s : Tape) (r : Nat) (h : s.length≤r+r/2) :
    act (rep w (5^r)) s=s := by
  let t := s ++ List.replicate (r+r/2-s.length) 0
  have g := reach w t (r/2) (r%2) (by
    unfold t
    rw [List.length_append,List.length_replicate];omega)
  have a : 25^(r/2)*5^(r%2)=5^r := by
    rw [show 25=5^2 by rfl,←Nat.pow_mul,←Nat.pow_add,show 2*(r/2)+r%2=r by omega]
  unfold t at g
  rw [a,Action.extend] at g
  exact List.append_inj_left g (Action.length ..)

end Rule30.ForwardLoom.Bobbin.Fifo.Affine
