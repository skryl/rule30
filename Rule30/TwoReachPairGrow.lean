import Rule30.TwoReachPairEdit

/-!
A six-label alternating transfer. Each nonzero pair moves one unit
to the other register. An empty sender is reloaded with one and the
direction reverses. Both senders become arbitrarily large and the
gaps between successive empty tests diverge.
-/
namespace Rule30.Two.Reach.Pair.Grow
open Ray (State Table)
open Register (Reg)

def table : Table 5 := fun q =>
  if q=0 then .decX 1 2 else if q=1 then .incY 0 else if q=2 then .incX 3
  else if q=3 then .decY 4 5 else if q=4 then .incX 3 else .incY 0

def phase (b : Bool) (j k : Nat) : State 5 :=
  if b then ⟨3,k+1,j-k⟩ else ⟨0,j-k,k+1⟩

def start := phase false 0 0
def side (j : Nat) := decide (j%2=1)
def clock : Nat → Nat
  | 0 => 0
  | j+1 => clock j+j+1

theorem send (b : Bool) {j k : Nat} (a : k<j) :
    twice table (phase b j k)=phase b j (k+1) := by
  cases b <;> simp [phase,twice,step,table,show j-k≠0 by omega] <;> omega

theorem change (j : Nat) : side (j+1)=(!side j) := by
  by_cases h : j%2=1
  · rw [side,side,decide_eq_true h,decide_eq_false (by omega)];rfl
  rw [side,side,decide_eq_false h,decide_eq_true (by omega)];rfl

theorem reverse (j : Nat) :
    twice table (phase (side j) j j)=phase (side (j+1)) (j+1) 0 := by
  rw [change]
  cases side j <;> simp [phase,twice,step,table]

private theorem next (i : Nat) :
    atStart table start (i+1)=twice table (atStart table start i) :=
  advance _ _ _

theorem output (j : Nat) {k : Nat} (a : k≤j) :
    atStart table start (clock j+k)=phase (side j) j k := by
  induction j generalizing k with
  | zero => rw [show k=0 by omega];rfl
  | succ j ih =>
    induction k with
    | zero =>
      rw [Nat.add_zero,clock,next,ih (Nat.le_refl j),reverse]
    | succ k ik => rw [←Nat.add_assoc,next,ik (by omega),send _ a]

theorem position (j : Nat) {k : Nat} (h : k≤j) :
    parity start.pc (input table start) (clock j+k)=low (phase (side j) j k) := by
  rw [carried,output j h]

theorem both_unbounded (n : Nat) :
    let r := read table start (input table start) (2*(clock (2*n)+n))
    n≤r.x ∧ n≤r.y := by
  rw [full]
  change n≤(atStart table start (clock (2*n)+n)).x ∧
    n≤(atStart table start (clock (2*n)+n)).y
  rw [output _ (by omega)]
  unfold phase
  split <;> simp <;> omega

def pauses (r t : Reg) := r.val%2=t.val%2 ∨ r.val/2=t.val/2

def stream := parity start.pc (input table start)

theorem moving (j : Nat) {k : Nat} (a : k<j) :
    ¬pauses (stream (clock j+k)) (stream (clock j+k+1)) := by
  rw [stream,position j (by omega : k≤j),show clock j+k+1=clock j+(k+1) by omega,
    position j a]
  unfold pauses phase
  cases side j <;> simp only [if_true,Bool.false_eq_true,if_false,low] <;> omega

theorem pause (j : Nat) : pauses (stream (clock j+j)) (stream (clock j+j+1)) := by
  rw [stream,position j (Nat.le_refl j),carried,next,output j (Nat.le_refl j),reverse]
  unfold pauses phase
  rw [change]
  cases side j <;> simp only [if_true,Bool.false_eq_true,if_false,low,Bool.not_false,
    Bool.not_true] <;> omega

/-- The raw pair-boundary parities have no eventual period. -/
theorem nonperiodic (n d : Nat) (a : 0<d) : ∃ i, n≤i ∧ stream (i+d)≠stream i := by
  let j := n+d
  let i := clock j+j
  have u : n≤i := by unfold i j;omega
  have v : pauses (stream i) (stream (i+1)) := pause j
  have w : ¬pauses (stream (i+d)) (stream (i+1+d)) := by
    have g := moving (j+1) (show d-1<j+1 by unfold j;omega)
    rw [clock,show clock j+j+1+(d-1)=i+d by unfold i;omega,
      show i+d+1=i+1+d by omega] at g
    exact g
  by_cases b : stream (i+d)=stream i
  · refine ⟨i+1,by omega,fun e => w ?_⟩
    rw [b,e];exact v
  exact ⟨i,u,b⟩

def junction (k : Nat) := clock (2*k)+2*k
def option (k : Nat) : State 5 := ⟨0,1,2*k+1⟩

theorem junction_state (k : Nat) :
    atStart table start (junction k)=⟨0,0,2*k+1⟩ := by
  rw [junction,output (2*k) (Nat.le_refl _),phase,if_neg (by
    rw [side,decide_eq_true_eq];omega),Nat.sub_self]

theorem alternatives (k : Nat) :
    twice table (atStart table start (junction k))=⟨3,1,2*k+1⟩ ∧
    twice table (option k)=⟨0,0,2*k+2⟩ := by
  rw [junction_state]
  simp [twice,table,step,option]

/-- At infinitely many empty tests the raw low-site edit changes
the second instruction from INC X to INC Y. Both next parities
change in the actual Rule 30 comparison orbit. -/
theorem influence (k : Nat) :
    stream (junction k)=2 ∧ stream (junction k+1)=3 ∧
    Register.decode (after table start (junction k) (2*fields 5))=0 := by
  have e : tag (atStart table start (junction k))=tag (option k) := by
    rw [junction_state];rfl
  have a : low (atStart table start (junction k))=2 := by
    rw [junction_state];apply Fin.ext;simp [low]
  have b : low (option k)=3 := by apply Fin.ext;simp [option,low]
  rw [stream,carried,carried,next,(alternatives k).1,steer]
  have z := result table (option k)
  rw [b,(alternatives k).2] at z
  rw [found,aim,carried,e,a,show Register.swap 2=3 by rfl,z]
  refine ⟨rfl,?_,?_⟩ <;> apply Fin.ext <;> simp [low]

end Rule30.Two.Reach.Pair.Grow
