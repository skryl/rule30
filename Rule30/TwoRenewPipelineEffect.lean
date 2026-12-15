import Rule30.TwoRenewPipelineRewrite

/-!
If a first-stage borrow reaches the changed digit, the digit of the
result toggles and higher first-stage bits stay fixed. Otherwise the
changed result equals a normal signed run with the corresponding
input toggled, including carry propagation through the suffix.
-/
namespace Rule30.Two.Renewal.Pipeline
open Binary (Mode Word initial last active advance debt number amount outcome result)

variable {x y : Row} {d a c : Bool} {u v : Word}

theorem alternate (h : last u (initial c d)≠.dec) :
    edited d u a v c=signed d (u++(!a)::v) c ∧
    editMode d u a v c=outcome d (u++(!a)::v) c := by
  have p : ∀ b, (!(a ^^ b))=((!a) ^^ b) := by intro b;cases a <;> cases b <;> decide
  constructor
  · dsimp only [edited,revised,signed]
    rw [List.append_assoc,List.cons_append,append u,transform,change,if_neg h,p]
  rw [editMode,revisedExit,change,if_neg h,outcome,←Binary.high_finish,List.append_assoc,
    List.cons_append,Binary.last_append u,last]

theorem Active.alternate (h : Active x y d (u++a::v) c)
    (p : last u (initial c d)≠.dec) :
    (revisedView x u.length v.length).amount=result (amount d (u++(!a)::v)) c := by
  obtain ⟨l,r⟩ := Pipeline.alternate (a:=a) (v:=v) p
  obtain ⟨e,g⟩ := h.changed
  rw [View.amount,g.underflow,e,l,r,signed_value]

theorem toggle_borrow (v : Word) (a : Bool) (p : last u (initial c d)=.dec) :
    let b := number (signed d (u++a::v) c)
    let z := number (edited d u a v c)
    if a then b+2^(u.length+1)=z else z+2^(u.length+1)=b := by
  dsimp only [signed,edited,revised]
  rw [List.append_assoc,List.cons_append,append,transform,p,change,if_pos rfl,
    number,number, Binary.number_append,Binary.number_append,length,number,number,Nat.pow_succ]
  cases a <;> simp [active,Nat.mul_add] <;> omega

theorem Active.borrow (h : Active x y d (u++a::v) c)
    (p : last u (initial c d)=.dec) :
    let b := (watch x (u++a::v).length).amount
    let z := (revisedView x u.length v.length).amount
    if (watch x (u++a::v).length).post 2 then z=0
    else if a then b+2^(u.length+1)=z else z+2^(u.length+1)=b := by
  dsimp only [View.amount]
  rw [h.keeps,h.changed.1,h.read.2.1]
  cases (watch x (u++a::v).length).post 2
  · exact toggle_borrow v a p
  rfl

theorem odd_positive (u : Word) : last u (initial true true)≠.dec :=
  no_debt u (by decide)

theorem Active.debit_one (h : Active x y true (u++false::v) true)
    (p : amount true (u++false::v)=1) :
    (revisedView x u.length v.length).amount=2^(u.length+1) ∧
    (revisedView x u.length v.length).residual=2^(u.length+1)-1 ∧
    (revisedView x u.length v.length).zero=false := by
  have e := h.alternate (odd_positive u)
  rw [Binary.amount,Binary.number_append,number] at p
  rw [Binary.result,Binary.amount,Binary.number_append,number,Nat.mul_add] at e
  simp [Nat.mul_eq_zero] at p
  have z := p.2.resolve_left (Nat.ne_of_gt (Nat.pow_pos (by decide)))
  simp [p.1,z] at e
  have a : (revisedView x u.length v.length).amount=2^(u.length+1) := by
    rw [Nat.pow_succ]
    omega
  obtain ⟨b,l⟩ := h.changed.2.correct
  rw [a,decide_eq_false (Nat.ne_of_gt (Nat.pow_pos (by decide)))] at b
  exact ⟨a,by rw [l,a],b⟩

end Rule30.Two.Renewal.Pipeline
