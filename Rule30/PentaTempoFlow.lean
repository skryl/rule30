import Rule30.PentaTempo

/-! Raw costs compose across adjacent frames and consecutive sweeps. -/
namespace Rule30.Penta.Tempo
set_option Elab.async false

def charge (P u : Tape) : Tape → Nat
  | [] => 0
  | p::i => cost P u + charge P (send P p u).ones i

structure Flow (P i j u v : Tape) (n : Nat) : Prop where
  route : Maps P i j u v
  expense : charge P u i=n

variable {P i j k l u v w x : Tape} {p q : Digit} {m n : Nat}

theorem charge.add (P u v i : Tape) :
    charge P (u++v) i=charge P u i + charge P v (act P u i) := by
  induction i generalizing u v with
  | nil => rfl
  | cons p i ih =>
    rw [charge,charge,act,charge,cost.add,send.append]
    simp only [pre,ih]
    omega

theorem charge.extend (P u i j : Tape) :
    charge P u (i++j)=charge P u i + charge P (below P u i) j := by
  induction i generalizing u with
  | nil => exact (Nat.zero_add _).symm
  | cons p i ih =>
    rw [List.cons_append,charge,charge,below,ih,Nat.add_assoc]

theorem Flow.join (a : Flow P i j u v n) (b : Flow P j k w x m) :
    Flow P i k (u++w) (v++x) (n+m) := by
  exact ⟨a.route.join b.route,by rw [charge.add,a.route.1,a.expense,b.expense]⟩

theorem Flow.follow (a : Flow P i j u v n) (b : Flow P k l v w m) :
    Flow P (i++k) (j++l) u w (n+m) := by
  exact ⟨a.route.follow b.route,by rw [charge.extend,a.route.2,a.expense,b.expense]⟩

theorem Flow.stop (P u : Tape) : Flow P [] [] u u 0 := ⟨⟨rfl,rfl⟩,rfl⟩

theorem Flow.blank (P i : Tape) : Flow P i i [] [] 0 := by
  refine ⟨Maps.blank P i,?_⟩
  induction i with
  | nil => rfl
  | cons p i ih => rw [charge,show cost P []=0 by rfl,Nat.zero_add];exact ih

theorem Flow.head (e : send P p u=⟨q,v⟩) (a : Flow P i j v w n) :
    Flow P (p::i) (q::j) u w (cost P u+n) :=
  ⟨Maps.cons e a.route,by rw [charge,e]; exact congrArg _ a.expense⟩

theorem cleanCost (P u : Tape) (h : clean u=true) : cost P u=cost [] u := by
  induction u with
  | nil => rfl
  | cons r u ih =>
    rw [clean,List.all_cons,Bool.and_eq_true,bne_iff_ne] at h
    rw [cost,cost,ih h.2]
    simp only [price,h.1,↓reduceIte]

def test : Tape → Tape → Tape → Tape → Nat → Bool
  | [],[],u,v,n => u==v && n==0
  | p::i,q::j,u,v,n =>
    let s := send [] p u
    let b := cost [] u
    clean u && s.write==q && b≤n && test i j s.ones v (n-b)
  | _,_,_,_,_ => false

theorem certified (P : Tape) (h : test i j u v n=true) : Flow P i j u v n := by
  induction i generalizing j u n with
  | nil =>
    cases j with
    | cons => contradiction
    | nil =>
      rw [test,Bool.and_eq_true,beq_iff_eq,beq_iff_eq] at h
      rw [h.1,h.2]
      exact Flow.stop _ _
  | cons p i ih =>
    cases j with
    | nil => contradiction
    | cons q j =>
      simp only [test,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at h
      obtain ⟨⟨⟨cl,s⟩,b⟩,r⟩ := h
      have e : send P p u=⟨q,(send [] p u).ones⟩ := by
        rw [independent P u p cl,←s]
      have z := Flow.head e (ih r)
      rw [cleanCost P u cl,Nat.add_sub_of_le b] at z
      exact z

end Rule30.Penta.Tempo
