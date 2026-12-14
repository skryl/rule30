import Rule30.TwinPhysical

/-! Both apparent writes are identities on the ordinary execution. -/
namespace Rule30.Twin
open RingScan

def normal (p : Program) : Masks := fun k =>
  ⟨(p k).diff,(p k).diff,!(p k).diff,!(p k).diff⟩

def advance (op : Op) (v : Bool) := (!v || op.diff) ^^ op.neg

def fold (p : Program) (v : Bool) : Nat → Bool
  | 0 => v
  | k+1 => advance (p k) (fold p v k)

variable {n k i : Nat} (p : Program) (t : Masks) (v : Bool)

theorem normal_result (k : Nat) :
    result (p k) (normal p k) v=advance (p k) v := by
  unfold result main effective normal advance
  cases (p k).diff <;> cases v <;> rfl

theorem normal_carry (k : Nat) : carry p (normal p) v k=fold p v k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [carry,ih,normal_result,fold]

theorem inside {i : Nat} (h : ¬ (i<7 ∨ width n≤i)) :
    ∃ k r,k<n ∧ r<42 ∧ i=index k+r := by
  unfold width index at h
  exact ⟨(i-7)/42,(i-7)%42,by omega,by omega,by unfold index;omega⟩

theorem natural₁ {x : Tape}
    (a : ∀ k<n, x (index k+7)=(t k).first) (b : ∀ k<n, x (index k+20)=(t k).copy) :
    edit₁ t n x=x := by
  funext i
  by_cases h : i<7 ∨ width n≤i
  · rw [edit₁,if_pos h]
  obtain ⟨k,r,hk,hr,rfl⟩ := inside h
  rw [edit_first _ _ hk hr,patch]
  split
  · subst r; exact (a k hk).symm
  split
  · subst r;exact (b k hk).symm
  rfl

theorem natural₂ {x : Tape}
    (a : ∀ k<n, x (index k+7)=(t k).second) (b : ∀ k<n, x (index k+26)=(t k).next) :
    edit₂ t n x=x := by
  funext i
  by_cases h : i<7 ∨ width n≤i
  · rw [edit₂,if_pos h]
  obtain ⟨k,r,hk,hr,rfl⟩ := inside h
  rw [edit_second _ _ hk hr,later]
  split
  · subst r; exact (a k hk).symm
  split
  · subst r;exact (b k hk).symm
  rfl

theorem unedited₁ (n : Nat) :
    edit₁ (normal p) n (read₁ p n v)=read₁ p n v :=
  natural₁ _ (fun _ h => (physical p (normal p) v h).xorB)
    (fun _ h => (physical p (normal p) v h).operand)

theorem unedited₂ (n : Nat) :
    edit₂ (normal p) n (read₂ p (normal p) n v)=read₂ p (normal p) n v := by
  refine natural₂ _ (fun _ h => (physical p (normal p) v h).equalB) ?_
  intro k h
  rw [(physical p (normal p) v h).branch]
  simp [normal]

theorem second_date (n : Nat) :
    read₂ p (normal p) n v=atTime (seed p n v) (date₂ n) := by
  rw [read₂,unedited₁,read₁,following,Nat.add_sub_of_le (Nat.le_of_lt (order n).2.1)]

theorem third_date (n : Nat) :
    read₃ p (normal p) n v=atTime (seed p n v) (date₃ n) := by
  rw [read₃,unedited₂,second_date,following,Nat.add_sub_of_le (Nat.le_of_lt (order n).2.2)]

theorem ordinary (h : k<n) :
    Report (atTime (seed p n v) (date₁ n)) (atTime (seed p n v) (date₂ n))
      (atTime (seed p n v) (date₃ n)) k (p k) (normal p k) (fold p v k) := by
  have r := physical p (normal p) v h
  rw [read₁,second_date,third_date,normal_carry] at r
  exact r

theorem value (h : k<n) :
    atTime (seed p n v) (date₃ n) (index k+41)=fold p v (k+1) :=
  (ordinary p v h).output.trans (normal_result p _ k)

end Rule30.Twin
