import Rule30.ForwardLoomPairTokens

/-! An arbitrary first scan. The suffix already written at the start
of the induction stays ahead of output from the remaining inputs. -/
namespace Rule30.ForwardLoom.PairRead
open Switch (Command State applyTo)

def phase (p : Phase) (w : Word) : Phase := ⟨(p.val+w.length)%4,by omega⟩

def chunk (p : Phase) (b : Bool) : Word :=
  if b then if p=0 then [false] else if p=1 then [true] else [] else []

def writes (p : Phase) : Word → Word
  | [] => []
  | b::w => chunk p b ++ writes (p+1) w

def direct (p : Phase) : Word → Bool
  | [] => false
  | b::w => (p==2 && b) || direct (p+1) w

theorem move (p : Phase) (b : Bool) (w : Word) :
    phase p (b::w)=phase (p+1) w := by
  apply Fin.ext
  simp only [phase,List.length_cons,Fin.val_add,show (1:Fin 4).val=1 by decide]
  omega

theorem output (p : Phase) (b : Bool) : goal.emit p b=expand (chunk p b) := by
  rcases phases p with rfl|rfl|rfl|rfl <;> cases b <;> rfl

theorem sweep (p : Phase) (w z : Word) :
    Reach p (w++z) ↔ direct p w=true ∨ Reach (phase p w) (z++expand (writes p w)) := by
  induction w generalizing p z with
  | nil =>
    have h : phase p []=p := by apply Fin.ext;dsimp [phase];omega
    simp [writes,direct,h,expand]
  | cons b w ih =>
    rw [List.cons_append,pop,List.append_assoc,ih,move,output,writes,direct]
    simp only [expand,List.flatMap_append,List.append_assoc,Bool.or_eq_true,Bool.and_eq_true,
      beq_iff_eq,or_assoc]

theorem source (p : Phase) (w : Word) :
    Reach p w ↔ direct p w=true ∨
      fires ((writes p w).foldl turn (start (phase p w))) (phase p w) (writes p w) 0 := by
  have a := sweep p w []
  rw [List.append_nil,List.nil_append,tokens] at a
  exact a

def pass (f : Phase → Bool → Command) (p : Phase) : Word → List Command
  | [] => []
  | b::w => f p b :: pass f (p+1) w

theorem length (f : Phase → Bool → Command) (p : Phase) (w : Word) :
    (pass f p w).length=w.length := by
  induction w generalizing p with
  | nil => rfl
  | cons b w ih => rw [pass,List.length_cons,List.length_cons,ih]

theorem split (f : Phase → Bool → Command) (p : Phase) (w v : Word) :
    pass f p (w++v)=pass f p w++pass f (phase p w) v := by
  induction w generalizing p with
  | nil =>
    have h : phase p []=p := by apply Fin.ext;dsimp [phase];omega
    rw [h];rfl
  | cons b w ih => rw [List.cons_append,pass,ih,pass,move,List.cons_append]

/-- Commands supplied by one literal input bit and its slot. -/
def read (p : Phase) (b : Bool) : Command := fun s =>
  if b then
    if p=0 then turn s false else if p=1 then turn s true else if p=2 then .first else s
  else s

def revisit (q p : Phase) (b : Bool) : Command := fun s =>
  if q.val%2=0 ∧ p=1 ∧ b=true ∧ s=.second then .first else s

theorem readBit (p : Phase) (b : Bool) (s : State) :
    read p b s=if p=2 ∧ b=true then .first else (chunk p b).foldl turn s := by
  rcases phases p with rfl|rfl|rfl|rfl <;> cases b <;> rfl

theorem carried (p : Phase) (w : Word) (s : State) :
    (pass read p w).foldl applyTo s =
      if direct p w then .first else (writes p w).foldl turn s := by
  induction w generalizing p s with
  | nil => rfl
  | cons b w ih =>
    rw [pass,List.foldl_cons,ih,applyTo,readBit,writes,List.foldl_append,direct]
    simp only [Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq]
    by_cases e : p=2 ∧ b=true
    · simp [e,absorbed]
    simp [e]

theorem confirmed (q p : Phase) (w : Word) (s : State) :
    (pass (revisit q) p w).foldl applyTo s=.first ↔
      s=.first ∨ s=.second ∧ q.val%2=0 ∧ true∈writes p w := by
  induction w generalizing p s with
  | nil => simp [pass,writes]
  | cons b w ih =>
    rw [pass,List.foldl_cons,ih,writes,List.mem_append]
    by_cases e : q.val%2=0 <;> rcases phases p with rfl|rfl|rfl|rfl <;>
      cases b <;> cases s <;> simp [applyTo,revisit,chunk,e]

end Rule30.ForwardLoom.PairRead
