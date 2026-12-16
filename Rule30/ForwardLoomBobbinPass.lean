import Rule30.ForwardLoomBobbinTape

/-! A pass processes every five-bit record once. The next word
can be longer or shorter than the one at the start. -/
namespace Rule30.ForwardLoom.Bobbin
open HiddenTile.Ivy.Fifo (Word line)

theorem ending (d : Nat) : consume ([false,false]++zeros (pads d))=zeros (5*(d+1)) := by
  have e : 2+pads d=5+5*(d+1) := by unfold pads;omega
  have a : [false,false]++zeros (pads d)=zeros (2+pads d) := by
    rw [Nat.add_comm];rfl
  rw [a,e,zeros.five,popO]

theorem wrapped (d : Nat) (i : Mode) :
    consume (tape d (pads d) i)=seed d (cycle i) := by
  cases i
  · simp only [tape,caps,Nat.sub_self,copies,List.nil_append,popX]
    simp [seed,cycle,tape,caps,copies]
  · simp only [tape,caps,Nat.sub_self,copies,List.nil_append,popY]
    simp [seed,cycle,tape,caps,copies]
  · simp only [tape,caps,Nat.sub_self,copies,List.nil_append,popW]
    simp [seed,cycle,tape,caps,copies]
  · simp only [tape,caps,Nat.sub_self,copies,List.nil_append,popZ]
    simp [seed,cycle,tape,caps,copies]
  · simp only [tape,caps,Nat.sub_self,copies,List.nil_append,List.append_assoc,popX]
    simpa [seed,cycle,tape,copies,List.append_assoc] using (rotate (pads d)).1
  · simp only [tape,Nat.sub_self,copies,List.nil_append,List.append_assoc,popB]
    simpa [seed,cycle,tape,copies,zeros,List.append_assoc] using (rotate (pads d)).2
  · simp only [tape,Nat.sub_self,copies,List.nil_append,ending]
    rfl
  · rw [tape,Nat.sub_eq_zero_of_le (show d+1≤pads d by unfold pads;omega)]
    rfl
  rfl

theorem drained (d j : Nat) (l : j≤d) :
    consume (tape d j .d)=tape d (j+1) (action (task d j) .d) := by
  rw [tape,show 5*(d+1-j)=5+5*(d+1-(j+1)) by omega,zeros.five,popO,
    task,if_neg (show j≠pads d by unfold pads;omega)]
  split
  · rename_i e
    rw [e,Nat.sub_self]
    rfl
  rfl

theorem transition (d j : Nat) (i : Mode) (h : Safe d j i) :
    consume (tape d j i)=
      tape d (if j=pads d then 0 else j+1) (action (task d j) i) := by
  by_cases p : j=pads d
  · subst j
    rw [if_pos rfl,task,if_pos rfl]
    exact wrapped _ _
  rw [if_neg p]
  by_cases q : i=.d
  · subst i
    exact drained d j (h.2 rfl)
  rw [ordinary q (by have := h.1;unfold span at this;omega),task,if_neg p]
  split <;> simp [action,q]

theorem exact (d : Nat) (i : Mode) (k : Nat) :
    line source (seed d i) (5*k)=tape d (k%span d) (track d i k) := by
  induction k with
  | zero => rw [Nat.zero_mod];rfl
  | succ k ih =>
    rw [five,ih,transition _ _ _ (safe _ _ _),modNext,track,op]

end Rule30.ForwardLoom.Bobbin
