import Rule30.TwoReachHighQuery

/-!
The new high flags survive to the next pair. A query enables a
table slot for the current label and two residual classes. It does
not choose between the two possible flag values inside a class.
-/
namespace Rule30.Two.Reach.High
open Ray (State Table)
open Register (Program Reg state decode swap)
open Pair (atStart)

variable {m : Nat}

def program (t : Nat) (p : Table m) (s : State m) : Program := fun j =>
  ⟨query t p s (j/fields m) (j%fields m),fun e r =>
    if e then update t p (j%fields m) r else r⟩

def base (m i : Nat) := fields m*i

def suffix (t : Nat) (p : Table m) (s : State m) (i : Nat) : Program :=
  fun j => program t p s (base m i+j)

def aim (t : Nat) (p : Table m) (s : State m) (i : Nat) := tag t (atStart p s i)

theorem progress (t : Nat) (p : Table m) (s : State m) (i : Nat) (r : Reg) {k : Nat}
    (h : k≤fields m) :
    state (suffix t p s i) r k=
    if aim t p s i<k then update t p (aim t p s i) r else r := by
  induction k with
  | zero => simp [state]
  | succ k ih =>
    have z : (base m i+k)/fields m=i := by
      rw [base,Nat.mul_add_div (by unfold fields;omega),Nat.div_eq_of_lt h,Nat.add_zero]
    have w : (base m i+k)%fields m=k := by rw [base,Nat.mul_add_mod,Nat.mod_eq_of_lt h]
    rw [state,ih (by omega)]
    simp only [Register.Instruction.step,suffix,program,z,w,query_iff,
      show tag t (atStart p s i)=aim t p s i by rfl]
    by_cases e : aim t p s i=k
    · rw [if_pos e,if_neg (by omega),if_pos (by omega),e]
    rw [if_neg e]
    by_cases a : aim t p s i<k
    · rw [if_pos a,if_pos (by omega)]
    rw [if_neg a,if_neg (by omega)]

theorem block (t : Nat) (p : Table m) (s : State m) (i : Nat) (r : Reg) :
    state (suffix t p s i) r (fields m)=update t p (aim t p s i) r := by
  rw [progress _ _ _ _ _ (Nat.le_refl _),if_pos (show aim t p s i<fields m from bound _ _)]

theorem shift (t : Nat) (p : Table m) (s : State m) (i j n : Nat) (r : Reg) :
    state (suffix t p s i) r (base m j+n)=
    state (suffix t p s (i+j)) (state (suffix t p s i) r (base m j)) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have w : suffix t p s i (base m j+n)=suffix t p s (i+j) n := by
      rw [suffix,suffix,base,base,base,Nat.mul_add,Nat.add_assoc]
    rw [←Nat.add_assoc,state,state,ih,w]

def valid (t : Nat) (p : Table m) (s r : State m) (i : Nat) :=
  ∀ n, aim t p s (i+n)=aim t p r n

theorem retarget {t : Nat} {p : Table m} {s r : State m} {i : Nat}
    (h : valid t p s r i) (n : Nat) :
    state (suffix t p s i) (code t r) (base m n)=code t (atStart p r n) := by
  induction n with
  | zero => rw [base,Nat.mul_zero];rfl
  | succ n ih =>
    have e : base m (n+1)=base m n+fields m := Nat.mul_succ _ _
    rw [e,shift,block,ih,h n,aim,result,atStart,atStart,Pair.advance]

theorem register (t : Nat) (p : Table m) (s : State m) (i : Nat) :
    state (program t p s) (code t s) (base m i)=code t (atStart p s i) := by
  have h : valid t p s s 0 := by intro n;rw [Nat.zero_add]
  have a := retarget h i
  have e : suffix t p s 0=program t p s := by funext n;rw [suffix,base,Nat.mul_zero,Nat.zero_add]
  rw [e] at a
  exact a

def sample (t : Nat) (p : Table m) (s : State m) (i : Nat) :=
  Register.cell (program t p s) (code t s) (base m i)

theorem physical (t : Nat) (p : Table m) (s : State m) (i : Nat) :
    let u := atStart p s i
    sample t p s i 7=flag t u.x ∧ sample t p s i 4=flag t u.y := by
  have a := Register.physical (program t p s) (code t s) (base m i)
  rw [register] at a
  exact ⟨a.1.trans (digits _ _).1,a.2.1.trans (digits _ _).2⟩

theorem decoded (t : Nat) (p : Table m) (s : State m) (i : Nat) :
    decode (sample t p s i)=code t (atStart p s i) := by
  have a := physical t p s i
  exact Register.decoded (a.1.trans (digits _ _).1.symm) (a.2.trans (digits _ _).2.symm)

theorem recurrence (t : Nat) (p : Table m) (s : State m) (i : Nat) :
    decode (sample t p s (i+1))=update t p (aim t p s i) (decode (sample t p s i)) := by
  rw [decoded,decoded,aim,result,atStart,atStart,Pair.advance]

def after (t : Nat) (p : Table m) (s : State m) (i n : Nat) :=
  Register.later (program t p s) (code t s) (base m i) (base m n)

theorem changed (t : Nat) (p : Table m) (s : State m) (i : Nat) {n : Nat} (h : 0<n) :
    decode (after t p s i n)=
      state (suffix t p s i) (swap (code t (atStart p s i))) (base m n) := by
  have l : 0<base m n := Nat.mul_pos (by unfold fields;omega) h
  obtain ⟨j,e⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt l)
  have a := Register.future (program t p s) (code t s) (base m i) j
  have b := Register.decoded a.1 a.2.1
  rw [Register.resume,register] at b
  rw [after,e]
  exact b

theorem steer (t : Nat) (p : Table m) (s : State m) (i : Nat) :
    decode (after t p s i 1)=update t p (aim t p s i) (swap (decode (sample t p s i))) := by
  rw [changed _ _ _ _ (by decide),decoded,base,Nat.mul_one,block]

theorem alternate {t : Nat} {p : Table m} {s r : State m} {i : Nat}
    (h : valid t p s r i) (u : code t r=swap (code t (atStart p s i))) {n : Nat} (g : 0<n) :
    decode (after t p s i n)=code t (atStart p r n) := by
  rw [changed _ _ _ _ g,←u,retarget h]

end Rule30.Two.Reach.High
