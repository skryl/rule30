import Rule30.CyclicScanBobbinCircuitRun

/-! A pair of independently installed timers puts one controlled write
phase around any phase-neutral computation. Three nested sweeps with
phases 2,0,3 suspend an unexpired depth word for two extra sweeps
and then reconstruct it exactly. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Circuit.Race

variable {s t : Digit} {u v w a b tape : Tape} {n k : Nat}

/-- Open a phase at sweep d and restore zero before the following word. -/
def guard (q : Digit) (d : Nat) (u : Tape) :=
  lift d (List.replicate q.val 3) ++ (u ++ lift d (List.replicate (5-q.val) 3))

theorem split (p q : Nat) (u : Tape) : lift (p+q) u=lift p (lift q u) := by
  induction p with
  | zero => rw [Nat.zero_add,lift]
  | succ p ih => rw [Nat.succ_add,lift,ih,lift]

theorem guard_runs (q : Digit) (k : Nat) (h : Runs n u v) :
    Runs n (guard q (n+k) u) (guard q k v) := by
  rw [guard,guard,split n k,split n k]
  exact (delayed _ _).append (h.append (delayed _ _))

theorem arm (q : Digit) (h : Runs n u v) :
    Runs n (guard q n u) (guard q 0 v) := guard_runs q 0 h

theorem fire (h : send s v=⟨s,w⟩) :
    Runs 1 (guard s 0 v) w := by
  have front : ∀p : Digit,send 0 (List.replicate p.val 3)=⟨p,[]⟩ := by decide
  have back : ∀p : Digit,send p (List.replicate (5-p.val) 3)=⟨0,[]⟩ := by decide
  apply Runs.step
  rw [guard,lift,lift,send.append,front,send.append,h,back]
  simp [pre]

theorem release (g : Runs n u v) (h : send s v=⟨s,w⟩) :
    Runs (n+1) (guard s n u) w := (arm s g).chain (fire h)

theorem joined (h : send s u=⟨s,v⟩) (g : send s a=⟨s,b⟩) :
    send s (u++a)=⟨s,v++b⟩ := by
  rw [send.append,h,g]
  rfl

def Plain (x : Tape) := ∀r∈x,r=0 ∨ r=3

theorem plain (n k : Nat) : Plain (lift n (List.replicate k 3)) := by
  induction n with
  | zero =>
    intro r h
    exact Or.inr (List.mem_replicate.mp h).2
  | succ n ih =>
    rw [lift]
    intro r h
    obtain ⟨d,m,h⟩ := List.mem_flatMap.mp h
    have good : ∀d : Digit,d=0 ∨ d=3 → Plain (earlier d) := by
      unfold Plain
      decide
    exact good d (ih d m) r h

/-- After phase 2 the 0 and 3 of a lifted timer have become 2 and 0.
One ordinary sweep changes these to 1 and 0, respectively. -/
def first (x : Tape) := x.map fun r => if r=3 then (0 : Digit) else 2
def second (x : Tape) := x.map fun r => if r=3 then (0 : Digit) else 1

theorem suspend (h : Plain u) :
    send 2 (lift 1 u)=⟨2,first u⟩ ∧ send 0 (first u)=⟨0,second u⟩ ∧
    send 3 (second u)=⟨3,u⟩ := by
  induction u with
  | nil => exact ⟨rfl,rfl,rfl⟩
  | cons r rs ih =>
    obtain ⟨x,y,z⟩ := ih fun d m => h d (List.mem_cons_of_mem r m)
    have one : send 2 (earlier r)=⟨2,first [r]⟩ ∧
        send 0 (first [r])=⟨0,second [r]⟩ ∧ send 3 (second [r])=⟨3,[r]⟩ := by
      rcases h r List.mem_cons_self with e|e <;> rw [e] <;> exact ⟨rfl,rfl,rfl⟩
    exact ⟨joined one.1 x,joined one.2.1 y,joined one.2.2 z⟩

def wait (d : Nat) (x : Tape) := guard 3 (d+2) (guard 2 d x)

theorem wait_runs (g : Runs n u v) (a : send 2 v=⟨2,w⟩)
    (c : send 0 w=⟨0,b⟩) (d : send 3 b=⟨3,tape⟩) :
    Runs (n+3) (wait n u) tape :=
  release ((release g a).chain (Runs.step c)) d

end Rule30.ForwardLoom.Bobbin.Fifo.Circuit.Race
