import Rule30.ForwardLoomBobbinSuffixInput

/-! Arbitrary raw prefixes also preserve the whole exhaustion problem, even with initial tape length fixed modulo five. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Suffix

open HiddenTile.Ivy.Fifo (Word line)
set_option Elab.async false
variable {n m : Nat} {w u v : Tape}

/-- Standard placement of the next one, using at most four zeros between ones. -/
def pack (p q : Digit) : Tape → Word
  | [] => List.replicate (distance p q) false
  | r::w => List.replicate (distance p r) false ++ true::pack (r+1) q w

theorem putZeros (p q : Digit) (v : Word) :
    scan p (List.replicate (distance p q) false++v)=scan q v := by
  have f (n : Nat) (p : Digit) :
      scan p (List.replicate n false++v)=scan (p+phase n) v := by
    induction n generalizing p with
    | zero => rw [show p+phase 0=p from (show ∀p : Digit,p+phase 0=p by decide) p];rfl
    | succ n ih =>
      rw [List.replicate_succ,List.cons_append,scan,ih,phase.add,
        show p+1+phase n=p+(phase n+1) from
          (show ∀a b : Digit,a+1+b=a+(b+1) by decide) p _]
      rfl
  rw [f,show p+phase (distance p q)=q from
    (show ∀a b : Digit,a+phase (distance a b)=b by decide) p q]

theorem packed (p q : Digit) (w : Tape) : scan p (pack p q w)=⟨q,w⟩ := by
  induction w generalizing p with
  | nil => rw [pack,←List.append_nil (List.replicate _ _),putZeros];rfl
  | cons r w ih => rw [pack,putZeros,scan,ih];rfl

theorem size (p q : Digit) (w : Tape) : (pack p q w).length≤5*w.length+4 := by
  induction w generalizing p with
  | nil => rw [pack,List.length_replicate,distance];omega
  | cons r w ih =>
    rw [pack,List.length_append,List.length_replicate,List.length_cons,List.length_cons,distance]
    have := ih (r+1)
    omega

theorem boundScan (p : Digit) (u : Word) : (scan p u).ones.length≤u.length := by
  induction u generalizing p with
  | nil => exact Nat.zero_le _
  | cons b u ih =>
    rw [scan,pre,List.length_append,List.length_cons]
    have := ih (p+1)
    cases b <;> simp only [if_pos,if_neg,List.length_cons,List.length_nil,
      Bool.false_eq_true,not_false_eq_true] <;> omega

theorem raw (u : Word) (q : Digit) :
    ∃m,m≤budget (4*(scan 0 u).ones.length)+2 ∧ ∀s : State,∃v : Word,
      (scan 0 (u++v)).write=q ∧ turns (scan 0 (u++v)) m=s ∧
      v.length+1≤5^(m+1)*(s.ones.length+1) := by
  obtain ⟨m,l,g⟩ := fixed q (scan 0 u).ones
  refine ⟨m,l,?_⟩
  intro s
  obtain ⟨v,e,b⟩ := g s
  refine ⟨pack (scan 0 u).write q v,?_⟩
  rw [scan.append,packed]
  refine ⟨rfl,e,?_⟩
  have := size (scan 0 u).write q v
  rw [Nat.pow_succ,Nat.mul_comm _ 5,Nat.mul_assoc]
  omega

theorem reproduce (u : Word) (q : Digit) :
    ∃m,m≤budget (4*(scan 0 u).ones.length)+2 ∧ ∀v : Word,∃w : Word,
      (scan 0 (u++w)).write=q ∧
      (exhausts (u++w) ↔ exhausts v) ∧
      (∀k,line source (u++w) (stamp (u++w) (m+1)+k)=line source v (v.length+k)) ∧
      w.length+1≤5^(m+1)*(v.length+1) := by
  obtain ⟨m,l,h⟩ := raw u q
  refine ⟨m,l,?_⟩
  intro v
  obtain ⟨w,p,e,b⟩ := h (scan 0 v)
  exact ⟨w,p,(same e).trans (halt v).symm,later e,
    Nat.le_trans b (Nat.mul_le_mul_left _ (Nat.succ_le_succ (boundScan _ _)))⟩

end Rule30.ForwardLoom.Bobbin.Fifo.Suffix
