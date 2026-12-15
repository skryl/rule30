import Rule30.DoubleRelayRestoreBranch

/-!
An ordinary two-counter zero test consists of DECJZ X followed by
INC X on the nonzero path. The two possible exits can each request
any signed Y operation. The second test sees the first restoration.
-/
namespace Rule30.Two.SignedRelay.Restore
variable {Q : Type} {a k b l : Nat} {z : Trace} {y : Row}

def decode (left right : Arm Q) (k l : Nat) (z : Trace) : Config Q :=
  let u := turn (terminal z k)
  let s := if terminal z k 3 then left else right
  ⟨s.exit (failure u l),amount z 5 k,output u l⟩

def cost (left right : Arm Q) (a : Nat) :=
  if a=0 then left.cost+1 else right.cost+2

private theorem arm (p : Q → Instr Q) (s : Arm Q) (v : s.Valid p) (a b : Nat) :
    iterateSource (Two.step p) (⟨s.entry,a,b⟩ : Config Q) s.cost=
      ⟨s.exit (s.op.rejected b),a,s.op.action b⟩ := by
  obtain ⟨m,e,n,r⟩ := s
  cases m <;> by_cases u : b=0 <;>
    simp [Arm.Valid,Arm.cost,Arm.exit,Move.rejected,Move.action,Move.plus,Move.minus,
      iterateSource,Two.step,u] at v ⊢ <;> simp [v,u]

theorem Coupled.source (p : Q → Instr Q) (entry undo : Q) (left right : Arm Q)
    (test : p entry=.decX undo left.entry) (inc : p undo=.incX right.entry)
    (yes : left.Valid p) (no : right.Valid p)
    (v : Coupled z ⟨left.op,right.op⟩ a k b l y) :
    decode left right k l z=
      iterateSource (Two.step p) (⟨entry,a,b⟩ : Config Q) (cost left right a) := by
  unfold decode
  dsimp only
  rw [v.xBank.value,v.zero,v.yBank.2.1,v.yBank.2.2.1,cost]
  by_cases e : a=0
  · have f : Two.step p ⟨entry,a,b⟩=⟨left.entry,a,b⟩ := by simp [Two.step,test,e]
    simp only [e,decide_true,if_true,Branch.choose] at *
    rw [iterateSource,f,arm p left yes]
  have f : Two.step p ⟨entry,a,b⟩=⟨undo,a-1,b⟩ := by simp [Two.step,test,e]
  have g : Two.step p ⟨undo,a-1,b⟩=⟨right.entry,a,b⟩ := by
    simp [Two.step,inc];omega
  simp only [e,decide_false,Bool.false_eq_true,if_false,Branch.choose]
  rw [iterateSource,f,iterateSource,g,arm p right no]

/-- Two complete restored tests. The first joins at the second test.
The second distinguishes the following Y instructions. -/
theorem source (p : Q → Instr Q) (entry undo second redo : Q) (left right : Arm Q)
    (first : p entry=.decX undo second) (restore : p undo=.incX second)
    (test : p second=.decX redo left.entry) (inc : p redo=.incX right.entry)
    (yes : left.Valid p) (no : right.Valid p)
    (fa : a<2^k) (fb : b+1<2^l) (target : Row) :
    let z := run (start ⟨left.op,right.op⟩ a k b l target)
    amount z 0 k=a ∧ amount z 2 k=amount z 4 k ∧ amount z 3 k=a ∧
    decode left right k l z=
      iterateSource (Two.step p) (⟨entry,a,b⟩ : Config Q)
        (cost left right a+(if a=0 then 1 else 2)) := by
  obtain ⟨u,v,w,g⟩ := machine ⟨left.op,right.op⟩ target fa fb
  refine ⟨u,v,w,?_⟩
  rw [g.source p second redo left right test inc yes no]
  by_cases e : a=0
  · have f : Two.step p ⟨entry,a,b⟩=⟨second,a,b⟩ := by simp [Two.step,first,e]
    rw [if_pos e,iterateSource,f]
  have f : Two.step p ⟨entry,a,b⟩=⟨undo,a-1,b⟩ := by simp [Two.step,first,e]
  have h : Two.step p ⟨undo,a-1,b⟩=⟨second,a,b⟩ := by simp [Two.step,restore];omega
  rw [if_neg e,iterateSource,f,iterateSource,h]

end Rule30.Two.SignedRelay.Restore
