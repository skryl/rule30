import Rule30.TwoSixValveSquare

/-!
Double every exponent and duplicate the label set. A test sees
the same zero status on both copies since positive even inputs
remain positive after the first decrement.
-/
namespace Rule30.Two.Six.Valve.Square
open Ray (Table Label)
variable {m : Nat}

def count (m : Nat) := 2*m+1

def ready (q : Label m) : Label (count m) :=
  ⟨q.val,by have := q.isLt;unfold count;omega⟩

def middle (q : Label m) : Label (count m) :=
  ⟨q.val+(m+1),by have := q.isLt;unfold count;omega⟩

def enter (q : Label m) : Instr (Label m) → Instr (Label (count m))
  | .incX _ => .incX (middle q)
  | .incY _ => .incY (middle q)
  | .decX _ _ => .decX (middle q) (middle q)
  | .decY _ _ => .decY (middle q) (middle q)
  | .halt => .halt

def leave : Instr (Label m) → Instr (Label (count m))
  | .incX q => .incX (ready q)
  | .incY q => .incY (ready q)
  | .decX a b => .decX (ready a) (ready b)
  | .decY a b => .decY (ready a) (ready b)
  | .halt => .halt

def table (p : Table m) : Table (count m) := fun q =>
  if l : q.val<m+1 then enter ⟨q.val,l⟩ (p ⟨q.val,l⟩)
  else leave (p ⟨q.val-(m+1),by have h := q.isLt;unfold count at h;omega⟩)

def config (c : Ray.State m) : Ray.State (count m) := ⟨ready c.pc,2*c.x,2*c.y⟩

theorem at_ready (p : Table m) (q : Label m) : table p (ready q)=enter q (p q) := by
  rw [table,dif_pos (show (ready q).val<m+1 from q.isLt)];rfl

theorem at_middle (p : Table m) (q : Label m) : table p (middle q)=leave (p q) := by
  rw [table,dif_neg (by unfold middle;dsimp;omega)]
  simp [middle]

theorem action (p : Table m) (c : Ray.State m) :
    Two.step (table p) (Two.step (table p) (config c))=config (Two.step p c) := by
  obtain ⟨q,x,y⟩ := c
  cases h : p q with
  | incX j | incY j =>
    simp [config,Two.step,at_ready,at_middle,h,enter,leave,Nat.mul_succ]
  | decX j k =>
    cases x <;> simp [config,Two.step,at_ready,at_middle,h,enter,leave,Nat.mul_succ]
  | decY j k =>
    cases y <;> simp [config,Two.step,at_ready,at_middle,h,enter,leave,Nat.mul_succ]
  | halt => simp [config,Two.step,at_ready,h,enter]

theorem checkpoint (p : Table m) (c : Ray.State m) (k : Nat) :
    iterateSource (Two.step (table p)) (config c) (2*k)=config (iterateSource (Two.step p) c k) := by
  induction k generalizing c with
  | zero => rfl
  | succ k ih =>
    rw [Nat.mul_succ,iterateSource,iterateSource,action,ih,iterateSource]

theorem stopped (p : Table m) (c : Ray.State m) :
    Two.stopped (table p) (config c) ↔ Two.stopped p c := by
  rw [Two.stopped,Two.stopped,config,at_ready]
  cases p c.pc <;> simp [enter]

theorem halts (p : Table m) (c : Ray.State m) :
    Halts (Two.step p) (Two.stopped p) c ↔
    Halts (Two.step (table p)) (Two.stopped (table p)) (config c) := by
  constructor
  · rintro ⟨n,s⟩
    exact ⟨2*n,by rw [checkpoint,stopped];exact s⟩
  rintro ⟨n,s⟩
  have e : ∃ k, n=2*k ∨ n+1=2*k := ⟨(n+1)/2,by omega⟩
  obtain ⟨k,l|l⟩ := e
  · rw [l,checkpoint,stopped] at s
    exact ⟨k,s⟩
  have y : Two.stopped (table p) (iterateSource (Two.step (table p)) (config c) (n+1)) := by
    have z := Two.fixed s 1
    rw [iterateSource,iterateSource] at z
    rw [Log.next_step,z]
    exact s
  rw [l,checkpoint,stopped] at y
  exact ⟨k,y⟩

end Rule30.Two.Six.Valve.Square
