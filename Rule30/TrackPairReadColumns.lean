import Rule30.TrackPairReadPrefix

/-! Packed columns 0 through n-1, followed by selection of a single
column per row. A target equal to n selects no column. -/
namespace Rule30.TrackPairRead.Wide
set_option Elab.async false
set_option maxHeartbeats 1600000

def labels (b n : Nat) := exclusive b n (rep b n)
def flag (p k : Nat) := if p=k then 1 else 0
def payload (b n p x : Nat) := if p<n then b^p*x else 0

variable {s r n p x : Nat}

theorem seq (f : Nat → Nat) (i : Nat) (u : ∀j,j<i → f j=1) : total f i=i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [totalStep,ih (fun j l => u j (by omega)),u _ (by omega)]

theorem numbers (l : n<r) (u : 1<r) : labels r n=poly r id n := by
  rw [labels,series u,prior u (by rw [seq _ _ (fun _ _ => rfl)];exact l)]
  exact same fun i _ => seq _ i (fun _ _ => rfl)

theorem single (b n p x : Nat) :
    poly b (fun k => if p=k then x else 0) n=payload b n p x := by
  induction n with
  | zero => simp [poly,payload]
  | succ n ih =>
    rw [back,ih]
    by_cases a : p=n
    · subst p;simp [payload]
    have u : p<n+1 ↔ p<n := by omega
    simp [a,payload,u]

theorem highSmall (s n : Nat) : small (2^(s+1)) (fun _ => 2^s) n := by
  intro i _
  change 2^s<2^(s+1)
  have := Nat.two_pow_pos s
  rw [Nat.pow_succ];omega

theorem expand (u : x<r) : small r (fun _ => x) n := fun _ _ => u

theorem key (l : n<2^s) (h : p<2^s) :
    detect (2^s*rep (2^(s+1)) n) (p*rep (2^(s+1)) n) (labels (2^(s+1)) n)=
      2^s*poly (2^(s+1)) (flag p) n := by
  have g := Nat.one_lt_two_pow (by omega : s+1≠0)
  have b : small (2^s) id n := fun i e => Nat.lt_trans e l
  rw [constant g,constant g,numbers (by rw [Nat.pow_succ];omega) g]
  exact detectEq (expand h) b

theorem maskFine (s n p : Nat) :
    small (2^(s+1)) (fun k => (2^(s+1)-1)*flag p k) n := by
  intro i _
  have := Nat.two_pow_pos (s+1)
  simp only [flag]
  split <;> simp <;> omega

theorem take (h : x<2^(s+1)) (n p : Nat) :
    (x*rep (2^(s+1)) n &&& (2^(s+1)-1)*poly (2^(s+1)) (flag p) n)=
      payload (2^(s+1)) n p x := by
  have g := Nat.one_lt_two_pow (by omega : s+1≠0)
  rw [constant g,factor,mask (expand h) (maskFine s n p),←single]
  apply same
  intro i a
  simp only [flag]
  by_cases v : p=i
  · rw [if_pos v,Nat.mul_one,Nat.and_two_pow_sub_one_of_lt_two_pow h,if_pos v]
  simp [v]

end Rule30.TrackPairRead.Wide
