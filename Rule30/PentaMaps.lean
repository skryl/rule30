import Rule30.Penta

/-! Horizontal and vertical composition of finite rows of the FIFO.
The two phase words list the entering and leaving write positions. -/
namespace Rule30.Penta

def act (P w : Tape) : Tape → Tape
  | [] => []
  | p::i => (send P p w).write::act P (send P p w).ones i

def below (P w : Tape) : Tape → Tape
  | [] => w
  | p::i => below P (send P p w).ones i

def Maps (P i j u v : Tape) := act P u i=j ∧ below P u i=v

variable {P i j k l u v w x : Tape} {p q : Digit}

theorem act.append (P u v i : Tape) : act P (u++v) i=act P v (act P u i) := by
  induction i generalizing u v with
  | nil => rfl
  | cons p i ih =>
    rw [act,send.append,act,act]
    exact congrArg (List.cons _) (ih _ _)

theorem below.append (P u v i : Tape) :
    below P (u++v) i=below P u i ++ below P v (act P u i) := by
  induction i generalizing u v with
  | nil => rfl
  | cons p i ih =>
    rw [below,send.append,below,act,below]
    exact ih _ _

theorem act.extend (P u i j : Tape) : act P u (i++j)=act P u i++act P (below P u i) j := by
  induction i generalizing u with
  | nil => rfl
  | cons p i ih => rw [List.cons_append,act,act,below,List.cons_append,ih]

theorem below.extend (P u i j : Tape) : below P u (i++j)=below P (below P u i) j := by
  induction i generalizing u with
  | nil => rfl
  | cons p i ih => rw [List.cons_append,below,below,ih]

theorem Maps.join (a : Maps P i j u v) (b : Maps P j k w x) :
    Maps P i k (u++w) (v++x) := by
  rw [Maps,act.append,below.append,a.1,a.2,b.1,b.2]
  exact ⟨rfl,rfl⟩

theorem Maps.follow (a : Maps P i j u v) (b : Maps P k l v w) :
    Maps P (i++k) (j++l) u w := by
  rw [Maps,act.extend,below.extend,a.1,a.2,b.1,b.2]
  exact ⟨rfl,rfl⟩

theorem Maps.blank (P i : Tape) : Maps P i i [] [] := by
  induction i with
  | nil => exact ⟨rfl,rfl⟩
  | cons p i ih => exact ⟨congrArg (List.cons p) ih.1,ih.2⟩

theorem Maps.cons (e : send P p u=⟨q,v⟩) (a : Maps P i j v w) :
    Maps P (p::i) (q::j) u w := by
  rw [Maps,act,below,e]
  exact ⟨congrArg (List.cons q) a.1,a.2⟩

theorem Maps.run (a : Maps P i j u v) (e : p::j=i++[q]) :
    turns P ⟨p,u⟩ i.length=⟨q,v⟩ := by
  obtain ⟨rfl,rfl⟩ := a
  induction i generalizing p u with
  | nil =>
    change [p]=[q] at e
    rw [(List.cons.inj e).1]
    rfl
  | cons r i ih =>
    rw [act,List.cons_append,List.cons.injEq] at e
    obtain ⟨rfl,e⟩ := e
    rw [List.length_cons,Nat.add_comm,turns.add,below]
    exact ih e

/-- During a selector trial no programmable command may occur. -/
def clean (u : Tape) := u.all fun r => r != 4

def check : Tape → Tape → Tape → Bool
  | [],w,v => w==v
  | p::i,w,v =>
    let s := send [] p w
    clean w && s.write==p && check i s.ones v

theorem independent (P u : Tape) (p : Digit) (a : clean u=true) :
    send P p u=send [] p u := by
  induction u generalizing p with
  | nil => rfl
  | cons r u ih =>
    rw [clean,List.all_cons,Bool.and_eq_true,bne_iff_ne] at a
    rw [send,send,ih _ a.2]
    simp only [put,a.1,↓reduceIte]

theorem checked (a : check i u v=true) (P : Tape) : Maps P i i u v := by
  induction i generalizing u with
  | nil =>
    exact ⟨rfl,beq_iff_eq.mp a⟩
  | cons p i ih =>
    rw [check,Bool.and_eq_true,Bool.and_eq_true,beq_iff_eq] at a
    apply Maps.cons _ (ih a.2)
    rw [independent _ _ _ a.1.1]
    exact congrArg (fun q => ForwardLoom.Bobbin.Fifo.State.mk q (send [] p u).ones) a.1.2

end Rule30.Penta
