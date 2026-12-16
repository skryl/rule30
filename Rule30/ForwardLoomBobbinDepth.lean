import Rule30.ForwardLoomBobbinDrive

/-! Compare two independently chosen depths by exhaustion. Each
symbol here means the absolute phase of a one. An ordinary sweep
at write phase zero removes one level of the substitution. A
completed operand moves the write phase to four. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Depth

def liftOne (b : Bool) : List Bool :=
  if b then [true,true,true,false,true,true] else [false]

def lift (w : List Bool) := w.flatMap liftOne
def base : List Bool := [true,true,true,true]
def tree : Nat → List Bool
  | 0 => base
  | n+1 => lift (tree n)

def digits (w : List Bool) : Tape := w.map fun b=>if b then 3 else 0
def escaped (w : List Bool) : Tape := w.map fun b=>if b then 2 else 4

theorem decode (w : List Bool) :
    send 0 (digits (lift w))=⟨0,digits w⟩ ∧
    send 4 (digits (lift w))=⟨4,escaped w⟩ := by
  induction w with
  | nil => exact ⟨rfl,rfl⟩
  | cons b w ih =>
    rw [lift,List.flatMap_cons,←lift,digits,List.map_append,←digits,←digits,
        send.append,send.append 4]
    have a : (send 0 (digits (liftOne b))).write=0 := by cases b <;> rfl
    have d : (send 4 (digits (liftOne b))).write=4 := by cases b <;> rfl
    rw [a,d,ih.1,ih.2]
    cases b <;> exact ⟨rfl,rfl⟩

theorem large (i : Nat) : tree i≠[] := by
  induction i with
  | zero => exact List.cons_ne_nil _ _
  | succ i ih =>
    rw [tree]
    cases a : tree i with
    | nil => contradiction
    | cons b w => cases b <;> exact List.cons_ne_nil _ _

def pair (i j : Nat) := State.mk 0 (digits (tree i)++digits (tree j))

theorem peel (i j : Nat) : turn (pair (i+1) (j+1))=pair i j := by
  change send 0 (digits (lift (tree i))++digits (lift (tree j)))=_
  rw [send.append,(decode _).1,(decode _).1]
  rfl

theorem peelMany (i j m : Nat) : turns (pair (i+m) (j+m)) m=pair i j := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [Nat.add_succ,Nat.add_succ,Nat.add_comm m 1,turns.add]
    change turns (turn (pair (i+m+1) (j+m+1))) m=_
    rw [peel,ih]

theorem matched : turn (pair 0 0)=⟨3,[]⟩ := rfl

theorem leftFirst (j : Nat) : turn (pair 0 (j+1))=⟨4,escaped (tree j)⟩ := by
  change send 0 (digits base++digits (lift (tree j)))=_
  rw [send.append,show send 0 (digits base)=⟨4,[]⟩ from rfl,(decode _).2]
  rfl

theorem rightFirst (i : Nat) :
    turns (pair (i+2) 0) 2=⟨4,escaped (tree i)⟩ := by
  have e : turn (pair (i+2) 0)=⟨4,digits (tree (i+1))⟩ := by
    change send 0 (digits (lift (tree (i+1)))++digits base)=_
    rw [send.append,(decode _).1,show send 0 (digits base)=⟨4,[]⟩ from rfl]
    simp [pre]
  rw [turns,turns,turns,e]
  exact (decode _).2

def Open (xs : Tape) := xs≠[] ∧ ∀r∈xs,r≠3
theorem allowed (w : List Bool) (a : w≠[]) : Open (escaped w) := by
  refine ⟨by simpa [escaped] using a,?_⟩
  intro r h
  obtain ⟨b,_,rfl⟩ := List.mem_map.mp h
  cases b <;> decide

theorem step (xs : Tape) (a : Open xs) :
    (send 4 xs).write=4 ∧ Open (send 4 xs).ones := by
  induction xs with
  | nil => exact False.elim (a.1 rfl)
  | cons r xs ih =>
    have h : r≠3 := a.2 r (List.mem_cons_self)
    have e (r : Digit) (h : r≠3) : next 4 r=4 ∧ put 4 r≠[] ∧ ∀d∈put 4 r,d≠3 := by
      decide +revert
    obtain ⟨c,b,f⟩ := e r h
    rw [send.cons,c]
    have v : (send 4 xs).write=4 ∧ ∀d∈(send 4 xs).ones,d≠3 := by
      by_cases g : xs=[]
      · subst xs; exact ⟨rfl,by simp [send,children,scan]⟩
      obtain ⟨i,_,k⟩ := ih ⟨g,fun d l=>a.2 d (List.mem_cons_of_mem r l)⟩
      exact ⟨i,k⟩
    refine ⟨v.1,by simp [pre,b],?_⟩
    intro d m
    rcases List.mem_append.mp m with l|l
    · exact f d l
    exact v.2 d l

theorem survives (xs : Tape) (a : Open xs) (n : Nat) :
    (turns ⟨4,xs⟩ n).ones≠[] := by
  induction n generalizing xs with
  | zero => exact a.1
  | succ n ih =>
    rw [Nat.add_comm n 1,turns.add]
    change (turns (send 4 xs) n).ones≠[]
    obtain ⟨e,b⟩ := step xs a
    rw [show send 4 xs=⟨4,(send 4 xs).ones⟩ from congrArg (fun p=>State.mk p _) e]
    exact ih _ b

end Rule30.ForwardLoom.Bobbin.Fifo.Depth
