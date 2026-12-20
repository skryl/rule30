import Rule30.TwoQuotient

/-!
One quotient order on an arbitrary array of literal markers. Two scans
of that array suffice using just eight states. For a divisor D ≤ 7 the
residues use 0 through D−1. The first scan tests divisibility. The
second counts groups again on success and sticks at state 7 on failure.
Every input position receives the same number of output positions.
-/
namespace Rule30.TrackSpool.Quotient
abbrev S := Fin 8
abbrev Tape := List Bool

/-- Both parameters use the minus-one convention of Two.Quotient.Order. -/
def count (d : Nat) (b : Bool) (q : S) : S :=
  if b then if q.val=d then 0 else if h : q.val<d ∧ q.val<7 then ⟨q.val+1,by omega⟩ else q
  else q

def scan (d : Nat) (q : S) : Tape → S
  | [] => q
  | b::w => scan d (count d b q) w

def collapse (q : S) : S := if q=0 then 0 else 7

def branch (d : Nat) (w : Tape) : S := collapse (scan d 0 w)

def finished (d : Nat) (w : Tape) : S := scan d (branch d w) w

def groups (d : Nat) (q : S) : Tape → Nat
  | [] => 0
  | b::w => (if b && decide (q.val=d) then 1 else 0) + groups d (count d b q) w

def block (d a : Nat) (q : S) (b : Bool) : Tape :=
  (b && decide (q=7)) :: List.replicate (a+1) (b && decide (q.val=d))

def image (d a : Nat) (q : S) : Tape → Tape
  | [] => []
  | b::w => block d a q b ++ image d a (count d b q) w

def output (d a : Nat) (w : Tape) := image d a (branch d w) w

theorem size (d a : Nat) (q : S) (w : Tape) :
    (image d a q w).length=(a+2)*w.length := by
  induction w generalizing q with
  | nil => simp [image]
  | cons b w ih =>
    rw [image,List.length_append,ih,List.length_cons,Nat.mul_succ]
    simp [block,Nat.add_comm]
    omega

theorem balance {d : Nat} (r : d<7) (q : S) (w : Tape) (s : q.val≤d) :
    (scan d q w).val≤d ∧
    (scan d q w).val + (d+1)*groups d q w=q.val+w.count true := by
  induction w generalizing q with
  | nil => simp [scan,groups,s]
  | cons b w ih =>
    have a : (count d b q).val≤d := by
      cases b
      · exact s
      simp only [count,if_true]
      split
      · exact Nat.zero_le _
      · rw [dif_pos (by omega)]
        simp only
        omega
    obtain ⟨m,n⟩ := ih _ a
    refine ⟨m,?_⟩
    rw [scan,groups,List.count_cons,Nat.mul_add]
    cases b
    · simp at *
      exact n
    by_cases u : q.val=d
    · rw [show count d true q=0 by simp [count,u]] at n ⊢
      simp [u] at n ⊢
      omega
    have z : (count d true q).val=q.val+1 := by
      simp [count,u,show q.val<7 by omega,show q.val<d by omega]
    rw [z] at n
    simp [u]
    omega

theorem measure {d : Nat} (r : d<7) (w : Tape) :
    (scan d 0 w).val=w.count true%(d+1) ∧
    groups d 0 w=w.count true/(d+1) := by
  obtain ⟨m,n⟩ := balance r 0 w (Nat.zero_le _)
  rw [show (0:S).val=0 by rfl,Nat.zero_add] at n
  rw [←n,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (by omega),
      Nat.add_mul_div_left _ _ (by omega),Nat.div_eq_of_lt (by omega),Nat.zero_add]
  exact ⟨rfl,rfl⟩

theorem sticky {d : Nat} (r : d<7) (w : Tape) : scan d 7 w=7 := by
  induction w with
  | nil => rfl
  | cons b w ih =>
    rw [scan,show count d b 7=7 by cases b <;> simp [count,show (7:S).val=7 by rfl,show 7≠d by omega]]
    exact ih

theorem control {d : Nat} (r : d<7) (w : Tape) :
    branch d w=(if w.count true%(d+1)=0 then 0 else 7) ∧
    finished d w=branch d w := by
  have z : scan d 0 w=0 ↔ w.count true%(d+1)=0 := by
    rw [Fin.ext_iff,(measure r w).1]
    rfl
  have u : branch d w=if w.count true%(d+1)=0 then 0 else 7 := by
    simp only [branch,collapse,z]
  refine ⟨u,?_⟩
  rw [finished,u]
  split
  · exact z.mpr (by assumption)
  exact sticky r w

end Rule30.TrackSpool.Quotient
