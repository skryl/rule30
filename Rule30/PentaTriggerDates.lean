import Rule30.PentaTriggerControl

namespace Rule30.Penta.Trigger
open HiddenTile.Ivy.Fifo (Word line)
open ForwardLoom.Bobbin.Fifo (scan phase)
set_option Elab.async false
variable {P u v w a b i j : Tape} {q : Bool} {k n : Nat}

theorem later (P u v : Tape) (q : Bool) (k n : Nat) (a : n≤k) :
    date P u v q k n < date P u v q k (n+1) := by
  apply Nat.lt_add_of_pos_right
  apply List.length_pos_iff.mpr
  intro w
  obtain ⟨t,e⟩ := written P u v q k n a
  rw [date,Binary.stamp,w] at e
  rw [List.length_nil,Nat.add_zero,w] at e
  contradiction

theorem ordered (P u v : Tape) (q : Bool) (k n m : Nat) (a : n<m) (b : m≤k+1) :
    date P u v q k n < date P u v q k m := by
  induction m with
  | zero => omega
  | succ m ih =>
    by_cases c : n=m
    · subst n;exact later _ _ _ _ _ _ (by omega)
    exact Nat.lt_trans (ih (by omega) (by omega)) (later _ _ _ _ _ _ (by omega))

theorem extra (P u v : Tape) (k n : Nat) (a : n≤k) :
    line (Binary.source P) (input true u v k) (date P u v true k (n+1))=
      [true,false,false,false,false] ++
        line (Binary.source P) (input false u v k) (date P u v false k (n+1)) := by
  rw [date,date,Binary.stamp,Binary.stamp,Binary.produced,Binary.produced]
  have h := before P u v true k n a
  have r := before P u v false k n a
  unfold date at h r
  rw [h,r]
  rfl

theorem cost (P u v : Tape) (k n : Nat) (a : n≤k) :
    date P u v true k (n+1) = date P u v false k (n+1)+5*n := by
  induction n with
  | zero => simp [date,Binary.stamp,line,HiddenTile.Ivy.Fifo.config,iterateSource,CTS.initial,input]
  | succ n ih =>
    have e := extra P u v k n (by omega)
    have f := ih (by omega)
    unfold date at *
    rw [Binary.stamp,Binary.stamp.eq_2 P (input false u v k) (n+1),e,List.length_append]
    simp only [List.length_cons,List.length_nil]
    omega

end Rule30.Penta.Trigger
