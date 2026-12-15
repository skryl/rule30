import Rule30.TwoReachPairState

/-!
Keep the high-part threshold itself in the live register. For any
positive threshold T, a common class conceals zero versus T. The
actual high flag resolves that distinction. Up to five classes
suffice to preserve the results of two ordinary instructions.
-/
namespace Rule30.Two.Reach.High
open Ray (State Table)
open Register (Reg)

def flag (t n : Nat) := decide (t≤n)

def bucket (t n : Nat) :=
  if t≤n then min (n-t) 2 else if n<2 then n else
  if n+1=t then 3 else if n+2=t then 4 else 2

def lift (t c : Nat) (b : Bool) :=
  if b then t+c else if c=3 then t-1 else if c=4 then t-2 else c

theorem hidden (t : Nat) (a : 0<t) :
    bucket t 0=bucket t t ∧ flag t 0=false ∧ flag t t=true := by
  simp [bucket,flag,a,Nat.ne_of_gt a]

theorem compact (n : Nat) :
    bucket 2 n=if n<4 then n%2 else 2 := by
  unfold bucket
  by_cases h : 2≤n
  · rw [if_pos h];split <;> omega
  rw [if_neg h,if_pos (by omega),if_pos (by omega)];omega

theorem small (t n : Nat) : bucket t n<5 := by
  unfold bucket
  split
  · omega
  split
  · omega
  split
  · omega
  split <;> omega

/-- Either an exact representative, or an entire interval on
which all next k steps agree about zero and the final flag. -/
def Near (t k x y : Nat) :=
  x=y ∨ (k≤x ∧ k≤y ∧ ((x+k<t ∧ y+k<t) ∨ (t+k≤x ∧ t+k≤y)))

theorem enough (t n : Nat) : Near t 2 (lift t (bucket t n) (flag t n)) n := by
  unfold Near lift flag
  by_cases h : t≤n
  · rw [decide_eq_true h,if_pos rfl,bucket,if_pos h]
    omega
  rw [decide_eq_false h,if_neg (by decide),bucket,if_neg h]
  by_cases a : n<2
  · rw [if_pos a,if_neg (by omega),if_neg (by omega)];omega
  rw [if_neg a]
  by_cases b : n+1=t
  · rw [if_pos b,if_pos rfl];omega
  rw [if_neg b]
  by_cases c : n+2=t
  · rw [if_pos c,if_neg (by decide),if_pos rfl];omega
  rw [if_neg c,if_neg (by decide),if_neg (by decide)]
  omega

variable {t k x y m : Nat}

theorem Near.left (a : Near t (k+1) x y) : Near t k (x-1) (y-1) := by
  unfold Near at *
  omega

theorem Near.right (a : Near t (k+1) x y) : Near t k (x+1) (y+1) := by
  unfold Near at *
  omega

theorem Near.stay (a : Near t (k+1) x y) : Near t k x y := by
  unfold Near at *
  omega

theorem Near.zero (a : Near t (k+1) x y) : x=0 ↔ y=0 := by
  unfold Near at *
  omega

theorem Near.same (a : Near t k x y) : flag t x=flag t y := by
  unfold Near at a
  rw [flag,flag,decide_eq_decide]
  omega

structure Agree (t k : Nat) (u s : State m) : Prop where
  label : u.pc=s.pc
  first : Near t k u.x s.x
  second : Near t k u.y s.y

theorem Agree.advance {u s : State m} (p : Table m) (a : Agree t (k+1) u s) :
    Agree t k (step p u) (step p s) ∧ Pair.Diff u s (step p u) (step p s) := by
  have b := a.first
  have c := a.second
  unfold step Pair.Diff
  rw [a.label]
  cases p s.pc <;> simp only [b.zero,c.zero] <;> try split
  all_goals
    refine ⟨⟨?_,?_,?_⟩,?_⟩
    · first | rfl | exact a.label
    · first | exact b.stay | exact b.left | exact b.right
    · first | exact c.stay | exact c.left | exact c.right
    · have x := b.zero
      have y := c.zero
      simp <;> omega

def code (t : Nat) (s : State m) : Reg :=
  ⟨(flag t s.x).toNat+2*(flag t s.y).toNat,by
    cases flag t s.x <;> cases flag t s.y <;> decide⟩

theorem Agree.same {u s : State m} (a : Agree t k u s) : code t u=code t s := by
  apply Fin.ext
  simp only [code,a.first.same,a.second.same]

theorem digits (t : Nat) (s : State m) :
    (code t s).val.testBit 0=flag t s.x ∧ (code t s).val.testBit 1=flag t s.y := by
  simp only [code]
  cases flag t s.x <;> cases flag t s.y <;> decide

def tag (t : Nat) (s : State m) := 25*s.pc.val+5*bucket t s.x+bucket t s.y
def fields (m : Nat) := 25*(m+1)

theorem bound (t : Nat) (s : State m) : tag t s<fields m := by
  have a := small t s.x
  have b := small t s.y
  unfold tag fields
  omega

def toy (m t j : Nat) (r : Reg) : State m :=
  ⟨⟨j/25%(m+1),Nat.mod_lt _ (by omega)⟩,lift t (j/5%5) (r.val.testBit 0),
    lift t (j%5) (r.val.testBit 1)⟩

theorem correct (t : Nat) (s : State m) :
    Agree t 2 (toy m t (tag t s) (code t s)) s := by
  have a := small t s.x
  have b := small t s.y
  have d : tag t s/25=s.pc.val := by unfold tag;omega
  have f : tag t s/5%5=bucket t s.x := by unfold tag;omega
  have g : tag t s%5=bucket t s.y := by unfold tag;omega
  constructor
  · apply Fin.ext
    exact (congrArg (·%(m+1)) d).trans (Nat.mod_eq_of_lt s.pc.isLt)
  all_goals
    simp only [toy,f,g,(digits t s).1,(digits t s).2]
    exact enough _ _

def update (t : Nat) (p : Table m) (j : Nat) (r : Reg) :=
  code t (Pair.twice p (toy m t j r))

theorem result (t : Nat) (p : Table m) (s : State m) :
    update t p (tag t s) (code t s)=code t (Pair.twice p s) :=
  (((correct t s).advance p).1.advance p).1.same

end Rule30.Two.Reach.High
