import Rule30.TwoRenewBinaryRegister

/-!
The unsigned word is exactly the result unless decrementing zero,
when every written bit is one and the packet reports underflow.
The zero bit applies directly to the saturated natural result.
-/
namespace Rule30.Two.Renewal.Binary
open Feedback.Five Feedback Recurrent Control

private theorem end_effect (d : Bool) (w : Word) (c : Bool) :
    credit (outcome d w c)=false ∧
    debt (outcome d w c)=(c && decide (amount d w=0)) := by
  unfold outcome finish amount
  by_cases h : number w=0
  · rw [if_pos h,h]
    cases c <;> cases d <;> decide
  rw [if_neg h,decide_eq_false (show d.toNat+2*number w≠0 by omega)]
  cases c <;> decide

private theorem start_effect (c d : Bool) :
    (!d).toNat+c.toNat+2*(credit (initial c d)).toNat=
      d.toNat+(!c).toNat+2*(debt (initial c d)).toNat := by
  decide +revert +kernel

variable {x y : Row} {w : Word} {d c : Bool}

theorem Active.balance (h : Active x y d w c) :
    before x w.length=amount d w ∧
    digits x w.length+c.toNat=
      amount d w+(!c).toNat+2^(w.length+2)*(exit x w.length 2).toNat := by
  obtain ⟨p,q⟩ := h.scan.balance
  obtain ⟨t,g⟩ := unit h.start
  obtain ⟨u,v⟩ := end_effect d w c
  rw [List.length_append,List.length_singleton,leading] at p
  rw [List.length_append,List.length_singleton,leading,high_finish,
    show finish w (initial c d)=outcome d w c from rfl,u,v] at q
  simp only [Bool.toNat_false,Nat.mul_zero,Nat.add_zero] at q
  rw [before,digits,t,g,p,amount,h.probe.2,Nat.pow_succ 2 (w.length+1),
    Nat.mul_right_comm (2^(w.length+1)) 2]
  have b := start_effect c d
  exact ⟨rfl,by rw [Nat.succ_eq_add_one,amount];unfold amount at q;omega⟩

theorem Active.read (h : Active x y d w c) :
    before x w.length=amount d w ∧
    value x w.length=result (amount d w) c ∧
    zero x w.length=decide (value x w.length=0) ∧
    (exit x w.length 2=true → digits x w.length+1=2^(w.length+2)) := by
  obtain ⟨p,t⟩ := h.balance
  obtain ⟨u,g⟩ := h.probe
  rw [g] at t
  have e : value x w.length=result (amount d w) c := by
    rw [value,g,result]
    cases c <;> by_cases a : amount d w=0 <;> simp [a] at t ⊢ <;> omega
  refine ⟨p,e,by rw [e,u],?_⟩
  rw [g,Bool.and_eq_true,decide_eq_true_eq]
  rintro ⟨rfl,b⟩
  simpa [b] using t

theorem Active.relay {z : Row} (h : Active x (Dense.load Binary.relay.tape z) d w c) :
    Held (frame (exit x w.length) 2) z (sign (zero x w.length)) := by
  have t := Binary.relay.run h.sent
  rw [(decide_zero d w c).2.2] at t
  rw [h.probe.1]
  exact t

end Rule30.Two.Renewal.Binary
