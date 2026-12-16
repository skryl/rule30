import Rule30.PentaTollEastStrikeGridFifoTag

/-! Exact source dynamics for the two-rule program on every input.
The nonempty homogeneous suffix has a phase-dependent length, but
only its presence and the literal input head are needed to predict
all future heads and the empty test. -/
namespace Rule30.Penta.Toll.East.StrikeGrid.Fifo.Cyclic
set_option Elab.async false
set_option maxHeartbeats 2000000
set_option maxRecDepth 650

def active (k : Nat) := decide (k%2=0)
def count (p : List Bool) : Nat → Nat
  | 0 => 0
  | k+1 => count p k + if p[k]?.getD false && active k then 1 else 0
def flag (p : List Bool) (k : Nat) := decide (0<count p k)

/-- At the end of the original word there are exactly twice as many
ones as active highs. Each further pair of commands returns to that
length. The middle command either adds one or removes one. -/
def size (p : List Bool) (k : Nat) :=
  if k≤p.length then 2*count p k else
  let n := 2*count p p.length
  if n=0 ∨ (k-p.length)%2=0 then n else if p.length%2=0 then n+1 else n-1

def tape (p : List Bool) (k : Nat) := p.drop k ++ List.replicate (size p k) true

variable {p : List Bool} {k : Nat}

theorem update (l : k<p.length) : flag p (k+1)=(flag p k || (p[k] && active k)) := by
  rw [flag,count,List.getElem?_eq_getElem l,Option.getD_some]
  cases p[k] <;> cases active k <;> simp [flag]

theorem complete (l : p.length≤k) : count p k=count p p.length := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le l
  induction d with
  | zero => rfl
  | succ d ih =>
    rw [←Nat.add_assoc,count,List.getElem?_eq_none (by omega),ih (by omega)]
    simp

theorem fixed (l : p.length≤k) : flag p k=flag p p.length := by
  rw [flag,complete l,flag]

theorem start (p : List Bool) : tape p 0=p := by simp [tape,size,count]

theorem before (l : k<p.length) :
    tape p k=p[k]::(p.drop (k+1)++List.replicate (2*count p k) true) := by
  rw [tape,List.drop_eq_getElem_cons l,size,if_pos (by omega)]
  rfl

theorem remaining (l : p.length≤k) : tape p k=List.replicate (size p k) true := by
  rw [tape,List.drop_eq_nil_of_le l,List.nil_append]

theorem after (l : p.length≤k) :
    size p k=let n := 2*count p p.length
      if n=0 ∨ (k-p.length)%2=0 then n else if p.length%2=0 then n+1 else n-1 := by
  by_cases d : k=p.length
  · subst k;simp [size]
  rw [size,if_neg (by omega)]

theorem occupied (l : p.length≤k) : 0<size p k ↔ flag p k=true := by
  rw [after l,fixed l,flag,decide_eq_true_eq]
  dsimp only
  split
  · omega
  split <;> omega

theorem empty (p : List Bool) (k : Nat) :
    tape p k=[] ↔ p.length≤k ∧ flag p p.length=false := by
  by_cases l : k<p.length
  · rw [before l]
    simp [show ¬p.length≤k by omega]
  have d : p.length≤k := by omega
  have a := occupied d
  rw [remaining d,fixed d] at *
  simp [d]
  cases e : flag p p.length <;> simp [e] at a ⊢ <;> omega

theorem headAfter (l : p.length≤k) : (tape p k).headD false=flag p k := by
  rw [remaining l]
  have h := occupied l
  cases a : size p k <;> simp [a] at h ⊢ <;> simp [h,List.replicate_succ]

theorem ones (a b : Nat) : List.replicate (a+b) true=List.replicate a true++List.replicate b true := by
  induction a with
  | zero => simp
  | succ a ih => rw [Nat.succ_add,List.replicate_succ,List.replicate_succ,ih,List.cons_append]

theorem produce (l : k<p.length) :
    CTS.next (Tag.config k (tape p k))=Tag.config (k+1) (tape p (k+1)) := by
  rw [before l,Tag.tick,tape,size,if_pos (show k+1≤p.length by omega),count,List.getElem?_eq_getElem l,
    Option.getD_some,active,Nat.mul_add,ones,List.append_assoc]
  cases p[k] && decide (k%2=0) <;> rfl

theorem change (l : p.length≤k) (z : 0<size p k) :
    size p (k+1)=size p k-1+(if k%2=0 then 2 else 0) := by
  have v := (occupied l).mp z
  rw [fixed l,flag,decide_eq_true_eq] at v
  rw [after (show p.length≤k+1 by omega),after l]
  dsimp only
  repeat' first | omega | split

theorem recycle (l : p.length≤k) (g : tape p k≠[]) :
    CTS.next (Tag.config k (tape p k))=Tag.config (k+1) (tape p (k+1)) := by
  have z : 0<size p k := by
    rw [remaining l] at g
    cases h : size p k with
    | zero => rw [h] at g;contradiction
    | succ => omega
  rw [remaining l,remaining (show p.length≤k+1 by omega),change l z]
  conv =>
    lhs
    rw [show size p k=size p k-1+1 by omega,List.replicate_succ,Tag.tick]
  rw [ones]
  by_cases d : k%2=0 <;> simp [d,List.replicate_succ]

theorem step (g : tape p k≠[]) :
    CTS.next (Tag.config k (tape p k))=Tag.config (k+1) (tape p (k+1)) := by
  by_cases l : k<p.length
  · exact produce l
  exact recycle (by omega) g

end Rule30.Penta.Toll.East.StrikeGrid.Fifo.Cyclic
