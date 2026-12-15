import Rule30.DoubleLiveLadder

/-!
Drain X into Y, then Y into X using alternating control labels.
An even return halts. An odd return adds two units to X and
starts again. The two additions preserve odd mass forever.
-/
namespace Rule30.Two.Ladder

inductive PC where
  | drain | addY | back (b : Bool) | addX (b : Bool) | boost | grow | stop
  deriving DecidableEq, Repr

def program : PC → Instr PC
  | .drain => .decX .addY (.back false)
  | .addY => .incY .drain
  | .back b => .decY (.addX b) (if b then .boost else .stop)
  | .addX b => .incX (.back (!b))
  | .boost => .incX .grow
  | .grow => .incX .drain
  | .stop => .halt

def high (n : Nat) := 2*n+2
def odd (k : Nat) := decide (k%2=1)

def state (n : Nat) (out : Bool) (k : Nat) : Config PC :=
  let a := k/2
  let b := n-(k+1)/2
  if out then
    if k=high n then ⟨.boost,n-2,0⟩
    else if k=2*n+1 then ⟨.grow,n-1,0⟩
    else ⟨if odd k then .addY else .drain,a,b⟩
  else ⟨if odd k then .addX (odd b) else .back (odd b),b,a⟩

variable {n k : Nat} {b : Bool}

theorem entry (n : Nat) : state n true (high n)=⟨.boost,n-2,0⟩ := by simp [state]

theorem start_X (n : Nat) : state n true (2*n)=⟨.drain,n,0⟩ := by
  simp [state,high,odd];omega

theorem start_Y (n : Nat) : state n false (2*n)=⟨.back false,0,n⟩ := by
  simp [state,odd,show (2*n+1)/2=n by omega]

theorem empty_X (n : Nat) : state n true 0=⟨.drain,0,n⟩ := by simp [state,high,odd]

theorem empty_Y (p : n%2=1) : state n false 0=⟨.back true,n,0⟩ := by simp [state,odd,p]

theorem turn (n : Nat) : step program (state n true 0)=state n false (2*n) := by
  rw [empty_X,start_Y];rfl

theorem expand (p : n%2=1) : step program (state n false 0)=state (n+2) true (high (n+2)) := by
  rw [empty_Y p,entry,Nat.add_sub_cancel];rfl

theorem regular (l : k<2*n) : step program (state n b (k+1))=state n b k := by
  have a : k+1≠high n := by unfold high;omega
  have c : k+1≠2*n+1 := by omega
  have d : k≠high n := by unfold high;omega
  have e : k≠2*n+1 := by omega
  by_cases t : k%2=1
  · have z : (k+1)%2≠1 := by omega
    have p : (k+1)/2≠0 := by omega
    cases b <;> simp [state,step,program,a,c,d,e,odd,t,z,p] <;> omega
  have z : (k+1)%2=1 := by omega
  have p : (k+1)/2=k/2 := by omega
  have f : (!odd (n-(k+1+1)/2))=odd (n-(k+1)/2) := by
    unfold odd
    by_cases v : (n-(k+1+1)/2)%2=1 <;> simp [v] <;> omega
  cases b <;> simp [state,step,program,a,c,d,e,show odd k=false from decide_eq_false t,
    show odd (k+1)=true from decide_eq_true z,f] <;> omega

theorem advance (pos : 2≤n) (l : k+1≤if b then high n else 2*n) :
    step program (state n b (k+1))=state n b k := by
  by_cases d : k<2*n
  · exact regular d
  cases b with
  | false => simp at l;omega
  | true =>
    simp only [if_true,high] at l
    rcases show k=2*n ∨ k=2*n+1 by omega with rfl|rfl
    · rw [start_X]
      simp [state,high,step,program];omega
    rw [show 2*n+1+1=high n from rfl,entry]
    simp [state,high,step,program];omega

theorem running (n k : Nat) (b : Bool) : ¬stopped program (state n b k) := by
  cases b <;> cases v : odd k <;> simp [state,v,stopped]
  all_goals repeat' first | split | (solve | simp [program])

end Rule30.Two.Ladder
