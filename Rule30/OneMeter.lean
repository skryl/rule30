import Rule30.OneGap

/-! One natural number and an overflow flag. Each primitive changes
the counter by a fixed amount, with a test only for zero. The
parameters in these primitives are constants for a fixed program. -/
namespace Rule30.One

inductive Meter where
  | up (n : Nat)
  | down (n : Nat)
  deriving DecidableEq

def Meter.amount : Meter → Nat
  | up n | down n => n

def Meter.spilled : Meter → Bool
  | up _ => false
  | down _ => true

def take (r : Nat) : Meter → Meter
  | .up 0 => .down r
  | .up (n+1) => .up n
  | .down d => .down (d+r)

def give (r : Nat) : Meter → Meter
  | .up n => .up (n+r)
  | .down 0 => .up r
  | .down (n+1) => .down (n+1-r)

def repeatOp {α : Type} (f : α → α) : Nat → α → α
  | 0, a => a
  | n+1, a => f (repeatOp f n a)

theorem repeat_add {α : Type} (f : α → α) (n m : Nat) (a : α) :
    repeatOp f (n+m) a=repeatOp f m (repeatOp f n a) := by
  induction m <;> simp [repeatOp, *]

theorem take_ok (r n d : Nat) (h : n≤d) :
    repeatOp (take r) n (.up d)=.up (d-n) := by
  induction n with
  | zero => rfl
  | succ k ih =>
    rw [repeatOp,ih (by omega),show d-k=d-(k+1)+1 by omega,take]

theorem take_more (r n d : Nat) (h : d<n) :
    repeatOp (take r) n (.up d)=.down ((n-d)*r) := by
  obtain ⟨m,e⟩ := Nat.exists_eq_add_of_le h
  rw [e,show d+1+m=d+(m+1) by omega,repeat_add,take_ok _ _ _ (Nat.le_refl _),
    Nat.sub_self,Nat.add_sub_cancel_left]
  clear e
  induction m with
  | zero => simp [repeatOp,take]
  | succ m ih => rw [repeatOp,ih,take,Nat.succ_mul (m+1)]

theorem give_sum (r n d : Nat) :
    repeatOp (give r) n (.up d)=.up (d+n*r) := by
  induction n with
  | zero => simp [repeatOp]
  | succ n ih => simp [repeatOp,ih,give,Nat.succ_mul,Nat.add_assoc]

theorem give_back (r n : Nat) (h : 0<r) :
    repeatOp (give r) n (.down (n*r))=.down 0 := by
  induction n with
  | zero => simp [repeatOp]
  | succ n ih =>
    have z : n.succ*r>0 := Nat.mul_pos (Nat.succ_pos _) h
    rw [Nat.add_comm n 1,repeat_add,repeatOp,repeatOp,
      show (1+n)*r=n.succ*r-1+1 by rw [Nat.add_comm 1 n,Nat.sub_add_cancel z],
      give,Nat.sub_add_cancel z,Nat.succ_mul,Nat.add_sub_cancel]
    exact ih

theorem give_new (r n d : Nat) (h : 0<r) (l : d≤n) :
    (repeatOp (give r) n (.down (d*r))).amount=(n-d)*r := by
  rw [show n=d+(n-d) from (Nat.add_sub_of_le l).symm,repeat_add,
    give_back _ _ h,Nat.add_sub_cancel_left]
  cases n-d with
  | zero => simp [Meter.amount,repeatOp]
  | succ m =>
    rw [Nat.add_comm m 1,repeat_add,repeatOp,repeatOp,give,give_sum]
    simp [Meter.amount,Nat.add_mul]

def scale (r d n : Nat) : Meter :=
  let a := repeatOp (take r) n (.up d)
  if a.spilled then .down (repeatOp (give r) n a).amount
  else repeatOp (give 1) n a

theorem stretch (r d n : Nat) (h : 0<r) :
    scale r d n=if n≤d then .up d else .down (d*r) := by
  unfold scale
  dsimp only
  split <;> rename_i a
  · split <;> rename_i b
    · simp [take_ok r n d b,Meter.spilled] at a
    rw [take_more _ _ _ (by omega),give_new _ _ _ h (by omega),
      show n-(n-d)=d by omega]
  split <;> rename_i b
  · rw [take_ok _ _ _ b,give_sum,Nat.mul_one,Nat.sub_add_cancel b]
  simp [take_more r n d (by omega),Meter.spilled] at a

/-- Leave the counter empty on a hit if the next operation is a write.
Otherwise restore the old value or the newly observed gap. -/
def check (skip : Bool) (d g : Nat) : Meter :=
  let a := repeatOp (take 0) g (.up d)
  if a.spilled && skip then a
  else
    let b := repeatOp (give 1) g (.up a.amount)
    if a.spilled then .down b.amount else b

theorem test (skip : Bool) (d g : Nat) :
    check skip d g=if d<g then .down (if skip then 0 else g) else .up d := by
  by_cases b : d<g
  · cases skip <;>
      simp [check,take_more _ _ _ b,Meter.spilled,Meter.amount,give_sum,b]
  simp [check,take_ok _ _ _ (Nat.le_of_not_lt b),Meter.spilled,Meter.amount,give_sum,b,
    Nat.sub_add_cancel (Nat.le_of_not_lt b)]

end Rule30.One
