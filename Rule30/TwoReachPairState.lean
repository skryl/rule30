import Rule30.TwoReachRegister

/-!
Two ordinary Minsky instructions can share one packet update.
Knowing each quotient by two only up to zero versus positive
suffices. Both low bits are read from the live register.
-/
namespace Rule30.Two.Reach.Pair
open Ray (State Table)
open Register (Reg)

variable {m n : Nat}

def bit (x : Nat) := if x<2 then 0 else 1
def fields (m : Nat) := 4*(m+1)
def tag (s : State m) := 4*s.pc.val+bit s.x+2*bit s.y
def low (s : State m) : Reg := ⟨s.x%2+2*(s.y%2),by omega⟩

def toy (m k : Nat) (r : Reg) : State m :=
  ⟨⟨k/4%(m+1),Nat.mod_lt _ (by omega)⟩,2*(k%2)+r.val%2,2*(k/2%2)+r.val/2⟩

theorem bounded (s : State m) : tag s<fields m := by
  unfold fields tag bit
  split <;> split <;> omega

def Close (n x y : Nat) :=
  x%2=y%2 ∧ (x=y ∨ (n≤x ∧ n≤y))

structure Agree (n : Nat) (u s : State m) : Prop where
  label : u.pc=s.pc
  first : Close n u.x s.x
  second : Close n u.y s.y

theorem enough (s : State m) : Agree 2 (toy m (tag s) (low s)) s := by
  constructor
  · apply Fin.ext
    have e : tag s/4=s.pc.val := by unfold tag bit;split <;> split <;> omega
    exact (congrArg (·%(m+1)) e).trans (Nat.mod_eq_of_lt s.pc.isLt)
  all_goals
    simp only [toy,low,Close,tag,bit]
    split <;> split <;> omega

theorem Agree.same {u s : State m} (a : Agree n u s) : low u=low s := by
  apply Fin.ext
  simp only [low,a.first.1,a.second.1]

def Diff (u s v t : State m) :=
  s.x+v.x=t.x+u.x ∧ s.y+v.y=t.y+u.y

theorem Agree.advance {u s : State m} (p : Table m) (a : Agree (n+1) u s) :
    Agree n (step p u) (step p s) ∧ Diff u s (step p u) (step p s) := by
  have h := a.label
  have b := a.first
  have c := a.second
  unfold Close at b c
  unfold step Diff
  rw [h]
  have ux : u.x=0 ↔ s.x=0 := by omega
  have uy : u.y=0 ↔ s.y=0 := by omega
  cases p s.pc <;> simp only [ux,uy] <;> try split
  all_goals
    refine ⟨⟨?_,?_,?_⟩,?_⟩ <;> simp [Close,h] <;> omega

def twice (p : Table m) (s : State m) := step p (step p s)

theorem pair (p : Table m) {u s : State m} (a : Agree 2 u s) :
    Agree 0 (twice p u) (twice p s) ∧ Diff u s (twice p u) (twice p s) := by
  obtain ⟨b,c⟩ := a.advance p
  obtain ⟨d,e⟩ := b.advance p
  refine ⟨d,?_⟩
  unfold twice Diff
  unfold Diff at c e
  omega

def update (p : Table m) (k : Nat) (r : Reg) := low (twice p (toy m k r))

theorem result (p : Table m) (s : State m) :
    update p (tag s) (low s)=low (twice p s) :=
  (pair p (enough s)).1.same

/-- Apply the observed signed counter changes to the full old state. -/
def extend (s u v : State m) : State m :=
  ⟨v.pc,s.x+v.x-u.x,s.y+v.y-u.y⟩

theorem extend_eq {s t u v : State m} (a : Agree n v t) (b : Diff u s v t) :
    extend s u v=t := by
  unfold Diff at b
  rw [extend,a.label,show s.x+v.x-u.x=t.x by omega,show s.y+v.y-u.y=t.y by omega]

def source (p : Table m) (s : State m) := iterateSource (step p) s

theorem forward (p : Table m) (s : State m) (i : Nat) :
    source p s (i+1)=step p (source p s i) := by
  induction i generalizing s with
  | zero => rfl
  | succ i ih => exact ih (step p s)

theorem advance (p : Table m) (s : State m) (i : Nat) :
    source p s (2*(i+1))=twice p (source p s (2*i)) := by
  rw [Nat.mul_succ,forward,forward];rfl

end Rule30.Two.Reach.Pair
