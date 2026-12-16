import Rule30.PentaTempoFlow

/-! Extend a key by erased groups of five threes. The resulting width
and expense differ from fixed affine functions only by the difference
between the two phases. Opposite adapters cancel this difference. -/
namespace Rule30.Penta.Tempo
set_option Elab.async false

def threes (n : Nat) : Tape := List.replicate n 3

theorem thirds (P : Tape) (n : Nat) : cost P (threes n)=n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [threes,List.replicate_succ,cost,←threes,ih,Nat.add_comm];rfl

theorem null (P : Tape) (p : Digit) (n : Nat) :
    send P p (threes (5*n))=⟨p,[]⟩ := by
  have h : send P p (threes 5)=⟨p,[]⟩ := by
    rw [independent _ _ _ (by decide)]
    decide +revert
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Nat.mul_succ,show threes (5*n+5)=threes 5++threes (5*n) by rfl,send.append,h]
    exact ih

theorem shiftInfo (p q : Digit) :
    (shift p q).length≤4 ∧ ((shift p q).length+p.val)%5=q.val := by
  decide +revert

theorem keyInfo (p q : Digit) (w : Tape) :
    (key p q w).length≤5*w.length+4 ∧
    ((key p q w).length+p.val)%5=(w.length+q.val)%5 := by
  induction w generalizing p with
  | nil =>
    rw [key,List.length_nil,Nat.mul_zero,Nat.zero_add,Nat.zero_add,Nat.mod_eq_of_lt q.isLt]
    exact shiftInfo p q
  | cons r w ih =>
    rw [key,List.length_append,List.length_cons,List.length_cons]
    have := ih r
    have := shiftInfo p r
    omega

theorem keyCost (P : Tape) (p q : Digit) (w : Tape) :
    cost P (key p q w)=(key p q w).length+4*w.length := by
  have h (a b : Digit) : cost P (shift a b)=(shift a b).length := by
    rw [shift,List.length_replicate];exact thirds _ _
  induction w generalizing p with
  | nil => rw [key,h];rfl
  | cons r w ih =>
    rw [key,cost.add,cost,h,ih,List.length_append,List.length_cons,List.length_cons]
    rw [show price P 0=5 by rfl]
    omega

def pad (p q : Digit) (w : Tape) :=
  6*w.length+10+q.val-p.val-(key p q w).length

def padded (p q : Digit) (w : Tape) := threes (pad p q w) ++ key p q w

theorem sealWidth (p q : Digit) (w : Tape) :
    (padded p q w).length+p.val=6*w.length+10+q.val := by
  rw [padded,List.length_append,threes,List.length_replicate,pad]
  have := keyInfo p q w
  omega

theorem sealCost (P : Tape) (p q : Digit) (w : Tape) :
    cost P (padded p q w)+p.val=10*w.length+10+q.val := by
  rw [padded,cost.add,thirds,keyCost,pad]
  have := keyInfo p q w
  omega

theorem sealRun (P : Tape) (p q : Digit) (w : Tape) :
    send P p (padded p q w)=⟨q,w⟩ := by
  have h : 5*(pad p q w/5)=pad p q w := by
    unfold pad
    have := keyInfo p q w
    omega
  rw [padded,←h,send.append,null]
  exact unlock P p q w

theorem sealEnd (p : Digit) (w : Tape) :
    ∃ a, padded p 0 (w++[3])=a++(0::shift 3 0) := by
  have h : ∃ a, key p 0 (w++[3])=a++(0::shift 3 0) := by
    induction w generalizing p with
    | nil => exact ⟨shift p 3,rfl⟩
    | cons r w ih =>
      obtain ⟨a,t⟩ := ih r
      exact ⟨shift p r++(0::a),by rw [List.cons_append,key,t,List.append_assoc,List.cons_append]⟩
  obtain ⟨a,t⟩ := h
  exact ⟨threes (pad p 0 (w++[3]))++a,by rw [padded,t,List.append_assoc]⟩

end Rule30.Penta.Tempo
