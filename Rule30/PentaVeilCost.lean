import Rule30.PentaVeilClock

/-! Popping turns the current digit into 3 or 7. Appending puts
the new digits strictly above every existing position. -/
namespace Rule30.Penta.Veil
set_option Elab.async false

theorem rep (n : Nat) : R (n+1)=1+8*R n := by
  have := lengths n
  rw [R];omega

theorem begin_at (M : Key) (w : List Bool) :
    face w.length 0 M w=start w.length := by
  rw [face,start]
  induction w generalizing M with
  | nil => rfl
  | cons b w ih =>
    rw [List.length_cons,paint,digit,if_neg (by omega),Nat.add_sub_cancel,
      ih,rep]
    omega

theorem charged (m : Nat) (M : Key) (d : Bool) :
    digit m M d+fee (digit m M d)=paid m := by
  by_cases a : m=0 <;> by_cases b : d=M 0 <;> simp [fee,digit,paid,a,b]

theorem pop_cost (m k : Nat) (M : Key) (d : Bool) (w : List Bool) :
    face m k M (d::w)+8^k*fee (digit (m-k) (drop M k) d)=face m (k+1) M w := by
  induction k generalizing m M with
  | zero =>
    rw [face,paint,face,face,drop_zero,Nat.sub_zero,Nat.pow_zero,Nat.one_mul,
      Nat.add_right_comm,charged]
  | succ k ih =>
    rw [face,face,←ih,drop_succ,show m-1-k=m-(k+1) by omega,
      Nat.pow_succ,Nat.mul_comm (8^k) 8,Nat.mul_assoc,Nat.mul_add]
    omega

theorem paint_append (m : Nat) (M : Key) (w v : List Bool) (h : m≤w.length) :
    paint m M (w++v)=paint m M w+8^w.length*paint 0 (drop M w.length) v := by
  induction w generalizing m M with
  | nil =>
    simp at h
    subst m
    simp [paint]
  | cons d w ih =>
    rw [List.length_cons] at h
    rw [List.cons_append,paint,paint,ih (m-1) (tail M) (by omega),List.length_cons,
      drop_succ,Nat.pow_succ,Nat.mul_comm (8^w.length) 8,Nat.mul_assoc,Nat.mul_add]
    omega

theorem append_cost (m k : Nat) (M : Key) (w v : List Bool) (h : m≤k+w.length) :
    face m k M (w++v)=face m k M w+8^(k+w.length)*paint 0 (drop M (k+w.length)) v := by
  induction k generalizing m M with
  | zero =>
    rw [face,face,Nat.zero_add]
    exact paint_append _ _ _ _ (by omega)
  | succ k ih =>
    rw [face,face,ih (m-1) (tail M) (by omega),drop_succ,
      show k+1+w.length=k+w.length+1 by omega,Nat.pow_succ,
      Nat.mul_comm (8^(k+w.length)) 8,Nat.mul_assoc,Nat.mul_add]
    omega

theorem rotate (m : Nat) : paid m+base m=8*base (m-1) := by
  cases m with
  | zero => rfl
  | succ m => rw [base,base,rep,paid,if_neg (by omega),Nat.add_sub_cancel];omega

theorem phase (m k : Nat) (M : Key) (w : List Bool) :
    face m k M w+base m=8^k*(paint (m-k) (drop M k) w+base (m-k)) := by
  induction k generalizing m M with
  | zero => simp [face]
  | succ k ih =>
    rw [face,Nat.add_right_comm,rotate,Nat.add_comm (8*base _),←Nat.mul_add,ih,
      drop_succ,show m-1-k=m-(k+1) by omega,Nat.pow_succ,Nat.mul_comm (8^k) 8,
      Nat.mul_assoc]

theorem agrees {M N : Key} (w : List Bool) (h : ∀ i<w.length,M i=N i) :
    paint 0 M w=paint 0 N w := by
  induction w generalizing M N with
  | nil => rfl
  | cons d w ih =>
    rw [List.length_cons] at h
    rw [paint,paint,Nat.zero_sub,ih (M:=tail M) (N:=tail N)
      (fun i hi => h (i+1) (by omega)),digit,digit,h 0 (by omega)]

theorem weight (M : Key) (v : List Bool) (h : 0<v.length) :
    4*8^(v.length-1) ≤ paint 0 M v := by
  induction v generalizing M with
  | nil => simp at h
  | cons d w ih =>
    rw [paint,Nat.zero_sub,List.length_cons,Nat.add_sub_cancel]
    by_cases l : w.length=0
    · rw [l,Nat.pow_zero,digit,if_pos rfl];split <;> omega
    have b := ih (tail M) (by omega)
    have a : 8^w.length=8^(w.length-1)*8 := by
      rw [←Nat.pow_succ,show (w.length-1).succ=w.length by omega]
    rw [a];omega

end Rule30.Penta.Veil
