import Rule30.TwoQuotient

/-!
Exact quotient and remainder from a sequence of DECJZ X and INC Y.
The remainder lives entirely in the finite instruction pointer.
-/
namespace Rule30.Two.Quotient
variable {Q : Type} {p : Program Q} {q : Q} {u : Order Q}

theorem drain (h : p q=some u) (n r y : Nat) (l : r≤u.d) :
    ∃ k r', r'≤u.d ∧ n+r=r'+(u.d+1)*k ∧
      Runs p ⟨.read q r,n,y⟩ (n+k) ⟨.read q r',0,y+k⟩ := by
  induction n generalizing r y with
  | zero =>
    exact ⟨0,r,l,by simp,rfl⟩
  | succ n ih =>
    have a := one p ⟨.read q r,n+1,y⟩
    simp only [step,code,h,scan,Nat.succ_ne_zero,if_false,Nat.add_sub_cancel] at a
    by_cases d : r=u.d
    · rw [if_pos d] at a
      obtain ⟨k,i,b,e,g⟩ := ih 0 (y+1) (Nat.zero_le _)
      have f : Runs p ⟨.save q,n,y⟩ 1 ⟨.read q 0,n,y+1⟩ := rfl
      refine ⟨k+1,i,b,by rw [Nat.mul_succ];omega,?_⟩
      rw [show n+1+(k+1)=1+1+(n+k) by omega,show y+(k+1)=y+1+k by omega]
      exact (a.then f).then g
    rw [if_neg d] at a
    obtain ⟨k,i,b,e,g⟩ := ih (r+1) y (by omega)
    refine ⟨k,i,b,by omega,?_⟩
    rw [show n+1+k=1+(n+k) by omega]
    exact a.then g

theorem divide (h : p q=some u) (n : Nat) :
    Runs p (start (q,n)) (n+n/(u.d+1))
      ⟨.read q (n%(u.d+1)),0,n/(u.d+1)⟩ := by
  obtain ⟨k,r,l,e,g⟩ := drain h n 0 0 (Nat.zero_le _)
  simp only [Nat.add_zero,Nat.zero_add] at e g
  have d : n/(u.d+1)=k := by
    rw [e,Nat.add_mul_div_left _ _ (by omega),Nat.div_eq_of_lt (by omega),Nat.zero_add]
  have b : n%(u.d+1)=r := by
    rw [e,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (by omega)]
  rw [d,b]
  exact g

theorem empty (h : p q=some u) (r y : Nat) :
    Runs p ⟨.read q r,0,y⟩ 1 ⟨credit q (decide (r=0)) r,0,y⟩ := by
  simp [Runs,iterateSource,step,code,h,scan]

theorem rewards (p : Program Q) (q : Q) (b : Bool) (n x y : Nat) :
    Runs p ⟨credit q b n,x,y⟩ n ⟨.take q b,x+n,y⟩ := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    unfold Runs
    rw [iterateSource,show x+(n+1)=x+1+n by omega]
    exact ih (x+1)

theorem refill (h : p q=some u) (b : Bool) (x y : Nat) :
    Runs p ⟨.take q b,x,y⟩ (y*(u.rate b+2)+1)
      (start (u.exit b,x+(u.rate b+1)*y)) := by
  induction y generalizing x with
  | zero => simp [Runs,iterateSource,step,code,h,start]
  | succ y ih =>
    have f : Runs p ⟨.take q b,x,y+1⟩ 1 ⟨credit q b (u.rate b+1),x,y⟩ := by
      simp [Runs,iterateSource,step,code,h,credit]
    have g := f.then (rewards p q b (u.rate b+1) x y)
    rw [Nat.succ_mul,Nat.mul_succ (u.rate b+1) y,
      show y*(u.rate b+2)+(u.rate b+2)+1=1+(u.rate b+1)+(y*(u.rate b+2)+1) by omega,
      show x+((u.rate b+1)*y+(u.rate b+1))=x+(u.rate b+1)+(u.rate b+1)*y by omega]
    exact g.then (ih _)

end Rule30.Two.Quotient
