import Rule30.CouplerStripeHaloLoad

/-! Only the two input sites depend on the operand values. The entire
remaining row, including both exterior phases, is unchanged. -/
namespace Rule30.WriteChain.Halo
open Strip
open Rule30.Coupler
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

open Launch

private def Agree (v w : Word) (a b : Nat) :=
  ∀j,j≠a → j≠b → atBit v j=atBit w j

private theorem push {v w : Word} {a b : Nat} {c : Bool} (g : Agree v w a b) :
    Agree (c::v) (c::w) (a+1) (b+1) := by
  intro j p q
  cases j with
  | zero => rfl
  | succ j => exact g j (by omega) (by omega)

private theorem extend (v w : Word) (n : Nat) (g : Agree v w 11 14) :
    Agree (copies block0 n v) (copies block0 n w) (6*n+11) (6*n+14) := by
  induction n with
  | zero => exact g
  | succ n ih =>
    rw [copies,copies,show 6*(n+1)+11=6*n+11+6 by omega,
      show 6*(n+1)+14=6*n+14+6 by omega]
    exact push (push (push (push (push (push ih)))))

private theorem trailer (b q d e : Bool) (v : Word) :
    Agree (east0 b (guard q v)) (east0 d (guard e v)) 11 14 := by
  have a : Agree (b::false::false::guard q v++[true])
      (d::false::false::guard e v++[true]) 0 3 := by
    intro j p r
    cases j with
    | zero => contradiction
    | succ j =>
      cases j with
      | zero => rfl
      | succ j =>
        cases j with
        | zero => rfl
        | succ j =>
          cases j with
          | zero => contradiction
          | succ j => rfl
  exact push (push (push (push (push (push (push (push (push (push (push a))))))))))

theorem independent (m : Nat) (b q d e : Bool) (v : Word) (j : Int)
    (u : j≠22+12*↑m) (z : j≠25+12*↑m) :
    field m b q v j=field m d e v j := by
  have t : Agree (patch m b q v) (patch m d e v) (6*(2*m)+11+10) (6*(2*m)+14+10) :=
    push (push (push (push (push (push (push (push (push (push
      (extend _ _ (2*m) (trailer b q d e v)))))))))))
  unfold field seed
  split
  · split
    · rfl
    exact t _ (by omega) (by omega)
  rfl

end Rule30.WriteChain.Halo
