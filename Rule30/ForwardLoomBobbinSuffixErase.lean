import Rule30.ForwardLoomBobbinSuffixShrink

/-! Every FIFO prefix admits arbitrary continuations at a common later sweep, even with the current write position fixed. The sweep bound is quadratic in the prefix length. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Suffix

open HiddenTile.Ivy.Fifo (Word line)
set_option Elab.async false
variable {n m : Nat} {w u v : Tape}

def budget : Nat → Nat
  | 0 => 0
  | i+1 => budget i+(3*(i+1)+1)

theorem exactBudget (n : Nat) : 2*budget n=n*(3*n+5) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [budget,Nat.mul_add,ih,Nat.succ_mul n,show 3*(n+1)+5=3*n+5+3 by omega,
      Nat.mul_add n (3*n+5) 3]
    omega

theorem vanish (n : Nat) (w : Tape) (l : w.length≤n) :
    ∃ps,ps.length≤budget n ∧ walk w ps=[] := by
  induction n generalizing w with
  | zero => exact ⟨[],Nat.zero_le _,by rw [walk]; exact List.eq_nil_of_length_eq_zero (by omega)⟩
  | succ n ih =>
    by_cases a : w=[]
    · exact ⟨[],Nat.zero_le _,a⟩
    obtain ⟨ps,u,b⟩ := shrink a
    obtain ⟨qs,c,d⟩ := ih (walk w ps) (by omega)
    refine ⟨qs++ps,?_,by rw [walk.append,d]⟩
    rw [List.length_append,budget]
    omega

theorem bound (w : Tape) : (offsets w).length≤2*w.length := by
  induction w with
  | nil => exact Nat.zero_le _
  | cons r w ih =>
    have a : ∀r : Digit,(put 0 r).length≤2 := by decide
    rw [cons,List.length_cons]
    have := a r
    omega

/-- The appended FIFO realizes every target at the same sweep number. -/
def Stores (q : Digit) (w : Tape) (m : Nat) :=
  ∀ s : State, ∃v, turns ⟨q,w++v⟩ m=s ∧ v.length+1≤5^m*(s.ones.length+1)

theorem Stores.pull (q : Digit) (w : Tape) {p : Digit}
    (g : Stores p (send q w).ones m) : Stores q w (m+1) := by
  intro s
  obtain ⟨v,e,l⟩ := g s
  refine ⟨force q w ⟨p,v⟩,?_,?_⟩
  · rw [Nat.add_comm m,turns.add,turns,turns,forced]
    exact e
  have u : (force q w ⟨p,v⟩).length≤5*v.length+4 := cost ..
  rw [Nat.pow_succ,Nat.mul_comm _ 5,Nat.mul_assoc]
  omega

theorem realize (ps : Tape) (w : Tape) (e : walk (offsets w) ps.reverse=[]) :
    ∃ q,Stores q w (ps.length+1) := by
  induction ps generalizing w with
  | nil =>
    change (send 0 w).ones=[] at e
    refine ⟨0,?_⟩
    intro s
    refine ⟨force 0 w s,?_,?_⟩
    · rw [List.length_nil,turns,turns,forced,e,pre.nil]
    have := cost 0 w s
    rw [List.length_nil]
    omega
  | cons p ps ih =>
    rw [List.reverse_cons,walk.append,walk,walk] at e
    have g : walk (offsets (send p w).ones) ps.reverse=[] := by rw [shifted];exact e
    obtain ⟨q,h⟩ := ih _ g
    exact ⟨p,h.pull p w⟩

theorem arbitrary (w : Tape) (n : Nat) (l : w.length≤n) :
    ∃ q m,m≤budget (2*n)+1 ∧ Stores q w m := by
  have u := bound w
  obtain ⟨ps,f,g⟩ := vanish (2*n) (offsets w) (by omega)
  obtain ⟨q,h⟩ := realize ps.reverse w (by rw [List.reverse_reverse,g])
  exact ⟨q,_,by rw [List.length_reverse];omega,h⟩

theorem fixed (q : Digit) (w : Tape) :
    ∃ m,m≤budget (4*w.length)+2 ∧ Stores q w m := by
  obtain ⟨p,m,l,h⟩ := arbitrary (send q w).ones (2*w.length) (by rw [extent];exact bound w)
  rw [show 2*(2*w.length)=4*w.length by omega] at l
  exact ⟨m+1,by omega,h.pull q w⟩

end Rule30.ForwardLoom.Bobbin.Fifo.Suffix
