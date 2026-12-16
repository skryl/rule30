import Rule30.ForwardLoomBobbinCircuit
import Rule30.ForwardLoomBobbinCompare

/-! Exact, residue-free selection of an arbitrary output FIFO.
For four sweeps the write phase alone chooses a branch.
One further sweep sets the complete new state. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Exact

def phaseOf (x : Bool) : Digit := if x then 3 else 1

def sendFast (p : Digit) : Tape → State
  | [] => ⟨p,[]⟩
  | r::xs => pre (put p r) (sendFast (next p r) xs)

theorem sendFast.eq (p : Digit) (u : Tape) : sendFast p u=send p u := by
  induction u generalizing p with
  | nil => rfl
  | cons r u ih => rw [sendFast,send.cons,ih]

def passes (q : Digit) : Nat → Tape → Tape → Bool
  | 0,w,v => w==v
  | n+1,w,v =>
    let s := sendFast q w
    s.write==q && passes q n s.ones v

theorem passes.cons (q : Digit) (u v : Tape) (n : Nat) :
    passes q (n+1) u v=true ↔ (send q u).write=q ∧ passes q n (send q u).ones v=true := by
  rw [passes,sendFast.eq,Bool.and_eq_true,beq_iff_eq]

variable {n : Nat} {q : Digit} {u v w z : Tape}

theorem passes.empty (q : Digit) (n : Nat) : passes q n [] []=true := by
  induction n with
  | zero => rfl
  | succ n ih => exact (passes.cons ..).mpr ⟨rfl,ih⟩

theorem passes.join (a : passes q n u v=true) (b : passes q n w z=true) :
    passes q n (u++w) (v++z)=true := by
  induction n generalizing u w with
  | zero =>
    simp only [passes,beq_iff_eq] at a b ⊢
    rw [a,b]
  | succ n ih =>
    rw [passes.cons] at a b ⊢
    rw [send.append,a.1]
    exact ⟨b.1,ih a.2 b.2⟩

theorem passes.turn (a : passes q n u v=true) : turns ⟨q,u⟩ n=⟨q,v⟩ := by
  induction n generalizing u with
  | zero =>
    rw [passes,beq_iff_eq] at a
    rw [a];rfl
  | succ n ih =>
    rw [passes.cons] at a
    rw [Nat.add_comm n 1,turns.add,show turns ⟨q,u⟩ 1=⟨q,(send q u).ones⟩ from
      congrArg (fun p=>State.mk p _) a.1]
    exact ih a.2

def west (r : Digit) : Tape :=
  match r.val with
  | 0 => [1,1,1,0,0,0,4,0,1,0,0,0,0,3,3,1,1,4,0,0,4,3,3,3,0,0,1,1,1,0,0,0]
  | 1 => [1,1,1,0,0,0,1,1,1,1,4,0,3,3,0,0,0,0,1,4,3,3,3,1,1,1,0,0,0,3,3,4,0,0,4,3,3,3,0,0,
          1,1,1,0,0,0]
  | 2 => [0,0,1,1,0,0,3,3,1,1,1,1,0,0,0,3,1,1,1,1,2,3,3,3,3,4,0,0,4,0,0,0,3,1,1,1,3,3,1,1,
          1,4,0,1,0,0,0,0,3,3,4,0,0,4,3,3,3,0,0,1,1,1,0,0,0]
  | 3 => [0,0,1,1,0,3,1,3,3,3,3,0,0,1,1,1,0,0,0,3,3,1,1,4,0,0,4,3,3,3,0,0,1,1,1,0,0,0]
  | _ => [0,0,1,1,0,0,3,3,1,1,1,1,0,0,0,3,1,1,1,1,2,2,2,3,3,3,3,4,0,0,4,2,3,3,3,0,0,1,1,1,
          0,0,0]

def east (r : Digit) : Tape :=
  match r.val with
  | 0 => [0,0,1,1,0,0,3,3,1,1,1,1,0,0,0,3,1,1,1,1,2,2,2,3,3,3,3,4,0,0,4,0,0,1,3,3,3,1,1,1,
          0,0,1,1,1,0,0,0]
  | 1 => [0,0,1,1,0,0,0,1,1,3,3,1,0,0,0,3,3,2,2,2,2,0,0,0,0,3,1,1,1,0,0,0,0,3,3,1,1,1,4,0,
          0,4,3,3,3,0,0,1,1,1,0,0,0]
  | 2 => [0,0,1,1,0,0,3,3,1,1,1,1,0,0,0,3,1,1,1,1,2,2,2,2,1,3,3,1,1,1,1,0,1,2,1,1,1,1,0,0,
          0,0,3,3,0,0,0,4,3,3,3,0,0,1,1,1,0,0,0]
  | 3 => [0,0,1,1,0,0,3,3,1,1,1,1,0,0,3,1,3,3,1,2,1,1,1,1,0,0,0,0,1,0,0,0,0,3,3,1,1,1,4,0,
          0,4,3,3,3,0,0,1,1,1,0,0,0]
  | _ => [1,1,3,3,1,3,3,3,1,1,0,0,0,0,1,0,0,0,0,3,3,1,1,4,0,0,4,3,3,3,0,0,1,1,1,0,0,0]

theorem singleton (r : Digit) :
    passes 1 4 (west r) [r]=true ∧ passes 3 4 (west r) []=true ∧
    passes 1 4 (east r) []=true ∧ passes 3 4 (east r) [r]=true := by
  have e : ∀i : Digit,i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 := by decide
  rcases e r with rfl|rfl|rfl|rfl|rfl <;> decide +kernel

theorem path (u : Tape) :
    passes 1 4 (u.flatMap west) u=true ∧ passes 3 4 (u.flatMap west) []=true ∧
    passes 1 4 (u.flatMap east) []=true ∧ passes 3 4 (u.flatMap east) u=true := by
  induction u with
  | nil => exact ⟨rfl,rfl,rfl,rfl⟩
  | cons r u ih =>
    obtain ⟨a,b,c,d⟩ := singleton r
    obtain ⟨f,g,i,j⟩ := ih
    exact ⟨passes.join a f,passes.join b g,passes.join c i,passes.join d j⟩

def mux (u v : Tape) := u.flatMap west++v.flatMap east

theorem select (b : Bool) (u v : Tape) :
    passes (phaseOf b) 4 (mux u v) (if b then v else u)=true := by
  cases b
  · simpa using passes.join (path u).1 (path v).2.2.1
  exact passes.join (path u).2.1 (path v).2.2.2

def key (p : Digit) (s : State) := middle (steer p s.write s.ones)

theorem unlock (p : Digit) (s : State) : send p (key p s)=s := by
  rw [key,step2,chosen]

def Emit (b : Bool) (p : Digit) (w : Tape) (s : State) :=
  ∃a,passes (phaseOf b) 4 w a=true ∧ send p a=s

variable {b : Bool} {p : Digit} {s t : State}

theorem Emit.join (x : Emit b p u s) (y : Emit b s.write v t) :
    Emit b p (u++v) ⟨t.write,s.ones++t.ones⟩ := by
  obtain ⟨a,g,rfl⟩ := x
  obtain ⟨d,h,rfl⟩ := y
  exact ⟨a++d,passes.join g h,send.append _ _ _⟩

theorem Emit.apply (x : Emit b (phaseOf b) u s) :
    turns ⟨phaseOf b,u⟩ 5=s := by
  obtain ⟨a,g,rfl⟩ := x
  rw [turns,passes.turn g]
  rfl

def branch (p q : Digit) (s t : State) := mux (key p s) (key q t)

theorem branch.ok (p q : Digit) (s t : State) (b : Bool) :
    Emit b (if b then q else p) (branch p q s t) (if b then t else s) := by
  refine ⟨_,select b _ _,?_⟩
  cases b <;> exact unlock _ _

theorem transition (s t : State) (b : Bool) :
    turns ⟨phaseOf b,branch 1 3 s t⟩ 5=(if b then t else s) :=
  (branch.ok 1 3 s t b).apply

end Rule30.ForwardLoom.Bobbin.Fifo.Exact
