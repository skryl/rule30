import Rule30.ForwardLoomBobbinDuetStep

/-! Exact finite unrollings of arbitrary two-counter programs on the same
five appendants. The control size depends on the budget. Each operand
is a separate run of one fixed 30-bit X/Y record. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Duet
open HiddenTile.Ivy.Fifo (Word line)

variable {Q : Type}

def input (c : Control) (x y : Nat) := Spool.input (loadPair c x y).ones
def data (x : Nat) := (List.replicate (Scale.size x) (Spool.stream [1])).flatten

theorem stream (m : Nat) :
    Spool.stream (units m)=(List.replicate m (Spool.stream [1])).flatten := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [units,Action.rep,Spool.join,←units,ih,List.replicate_succ,List.flatten_cons]

theorem separation (c : Control) (x y : Nat) : input c x y=
    Spool.stream c.left++data x++Spool.stream c.right++data y++load Spool.endPiece := by
  have h (w : Tape) : Spool.input w=Spool.stream w++load Spool.endPiece :=
    by simp only [Spool.input,load,Spool.stream,List.flatMap_append,List.append_assoc]
  rw [input,h,loadPair,lineUp,slot]
  simp only [Spool.join,stream,data]

theorem begin (c : Control) (x y : Nat) :
    read (input c x y) (stamp (input c x y) 2)=loadPair c x y :=
  Spool.launch _ 0

def tape (p : Program Q) (f : Table Q) (n : Nat) (s : Two.Config Q) :=
  input (program p f n s.pc) s.x s.y

theorem run (p : Program Q) (f : Table Q) (n : Nat) (s : Two.Config Q) :
    let w := tape p f n s
    ∃j,stamp w 2≤j ∧ read w j=frame f (iterateSource (Two.step p) s n) :=
  after p f n s _ _ (begin _ _ _)

theorem split (p : Program Q) (f : Table Q) (k n : Nat) :
    program p f (k+n)=program p (program p f n) k := by
  induction k with
  | zero => rw [Nat.zero_add,program]
  | succ k ih => rw [Nat.succ_add,program,program,ih]

theorem visit (p : Program Q) (f : Table Q) (n k : Nat) (s : Two.Config Q) (l : k≤n) :
    let w := tape p f n s
    ∃j,stamp w 2≤j ∧
      read w j=frame (program p f (n-k)) (iterateSource (Two.step p) s k) := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le l
  have e : tape p f (k+m) s=tape p (program p f m) k s := by rw [tape,split];rfl
  rw [Nat.add_sub_cancel_left,e]
  exact run _ _ _ _

def finish (p : Program Q) (q : Q) : Bool :=
  match p q with
  | .halt => true
  | _ => false

def judge (p : Program Q) : Table Q := fun q => discard (verdict (finish p q))
def board (p : Program Q) (n : Nat) (s : Two.Config Q) := tape p (judge p) n s

theorem terminal (p : Program Q) (n : Nat) (s : Two.Config Q) :
    let w := board p n s
    let r := iterateSource (Two.step p) s n
    ∃j,stamp w 2≤j ∧ read w j=verdict (finish p r.pc) := by
  obtain ⟨k,h,g⟩ := run p (judge p) n s
  let r := iterateSource (Two.step p) s n
  have a := cleared (verdict (finish p r.pc)) r.x r.y
  obtain ⟨j,b,d⟩ := a _ _ g
  exact ⟨j,Nat.le_trans h b,d⟩

theorem exhaustion (p : Program Q) (n : Nat) (s : Two.Config Q) :
    (∃t,line source (board p n s) t=[]) ↔ Two.stopped p (iterateSource (Two.step p) s n) := by
  obtain ⟨j,_,g⟩ := terminal p n s
  rw [rest _ j,g,ends,Two.stopped,finish]
  cases p (iterateSource (Two.step p) s n).pc <;> simp

theorem within (p : Program Q) (n : Nat) (s : Two.Config Q) :
    (∃t,line source (board p n s) t=[]) ↔
      ∃k,k≤n ∧ Two.stopped p (iterateSource (Two.step p) s k) := by
  rw [exhaustion]
  refine ⟨fun h=>⟨n,Nat.le_refl _,h⟩,?_⟩
  rintro ⟨k,l,h⟩
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le l
  have add (s : Two.Config Q) (k : Nat) :
      iterateSource (Two.step p) s (k+j)=
        iterateSource (Two.step p) (iterateSource (Two.step p) s k) j := by
    induction k generalizing s with
    | zero => rw [Nat.zero_add,iterateSource]
    | succ k ih => rw [Nat.succ_add,iterateSource,iterateSource,ih]
  rw [add,Two.fixed h]
  exact h

end Rule30.ForwardLoom.Bobbin.Fifo.Duet
