import Rule30.TwoRenewPipelineGate

/-!
A common word transformation covers the signed update and the
following debit. All bit lists run from low to high.
-/
namespace Rule30.Two.Renewal.Pipeline
open Binary (Mode advance initial active last credit debt Word number)

def transform : Word → Mode → Word
  | [],_ => []
  | d::w,m => (d ^^ active m)::transform w (advance d m)

theorem length (w : Word) (m : Mode) : (transform w m).length=w.length := by
  induction w generalizing m with
  | nil => rfl
  | cons d w ih => rw [transform,List.length_cons,List.length_cons,ih]

theorem append (u v : Word) (m : Mode) :
    transform (u++v) m=transform u m++transform v (last u m) := by
  induction u generalizing m with
  | nil => rfl
  | cons d u ih =>
    rw [List.cons_append,transform,transform,List.cons_append,last,ih]

private theorem local_balance (d : Bool) (m : Mode) :
    (d ^^ active m).toNat+(debt m).toNat+2*(credit (advance d m)).toNat=
      d.toNat+(credit m).toNat+2*(debt (advance d m)).toNat := by
  cases m <;> decide +revert +kernel

theorem balance (w : Word) (m : Mode) :
    number (transform w m)+(debt m).toNat+2^w.length*(credit (last w m)).toNat=
      number w+(credit m).toNat+2^w.length*(debt (last w m)).toNat := by
  induction w generalizing m with
  | nil => simp [transform,last,number,Nat.add_comm]
  | cons d w ih =>
    have p := ih (advance d m)
    have e := local_balance d m
    rw [transform,number,number,List.length_cons,last,Nat.pow_succ,
      Nat.mul_right_comm (2^w.length) 2 (credit _).toNat,
      Nat.mul_right_comm (2^w.length) 2 (debt _).toNat]
    omega

def negative (b : Bool) : Mode := if b then .dec else .done
def minus (w : Word) (b : Bool) := transform w (negative b)

theorem negative_step (d b : Bool) :
    advance d (negative b)=negative (b && !d) := by decide +revert +kernel

theorem minus_cons (d b : Bool) (w : Word) :
    minus (d::w) b=(d ^^ b)::minus w (b && !d) := by
  rw [minus,transform,negative_step,show active (negative b)=b by cases b <;> rfl]
  rfl

theorem transfer (w : Word) (m : Mode) :
    last (transform w m) (negative (spill m))=negative (spill (last w m)) := by
  induction w generalizing m with
  | nil => rfl
  | cons d w ih =>
    rw [transform,last,last,negative_step,←spill_step,ih]

theorem minus_append (u v : Word) (m : Mode) :
    minus (transform u m++v) (spill m)=
      minus (transform u m) (spill m)++minus v (spill (last u m)) := by
  rw [minus,append,transfer]
  rfl

theorem debt_exact (w : Word) (b : Bool) :
    last w (negative b)=negative (b && decide (number w=0)) := by
  induction w generalizing b with
  | nil => simp [last,number]
  | cons d w ih =>
    rw [last,negative_step,ih,number]
    cases d <;> cases b <;> simp [Nat.mul_eq_zero]

theorem spill_exact (w : Word) (m : Mode) :
    spill (last w m)=(spill m && decide (number (transform w m)=0)) := by
  have h := transfer w m
  rw [debt_exact] at h
  exact (show ∀ a b, negative a=negative b → a=b by decide) _ _ h.symm

theorem minus_balance (w : Word) :
    number (minus w true)+1=number w+2^w.length*(decide (number w=0)).toNat := by
  have h := balance w (negative true)
  rw [debt_exact,Bool.true_and] at h
  have p : ∀ b, credit (negative b)=false ∧ debt (negative b)=b := by decide
  simpa only [minus,(p _).1,(p _).2,Bool.toNat_true,Bool.toNat_false,Nat.mul_zero,Nat.add_zero]
    using h

end Rule30.Two.Renewal.Pipeline
