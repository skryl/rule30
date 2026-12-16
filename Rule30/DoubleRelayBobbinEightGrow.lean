import Rule30.DoubleRelayBobbinEightRun

/-! One fixed table grows on every positive input. Its decision sequence
on each individual input is not eventually periodic. Across inputs, any
finite decision string occurs. These are parity decisions in the generated
third pass, not preloaded phase choices. -/
namespace Rule30.DoubleRelay.Bobbin.Eight
set_option Elab.async false

def grow : Table := ⟨3,2,1⟩
def collatz : Table := ⟨1,2,1⟩
def decision (s : Table) (n k : Nat) : Bool := decide (value s n k%2=1)

theorem accelerated (n : Nat) :
    next collatz n=if n%2=0 then n/2 else (3*n+1)/2 := by
  simp only [next,collatz]
  split <;> omega

theorem expansion (n : Nat) : next grow n=(3*n+1)/2 := by
  simp only [next,grow]
  split <;> omega

theorem more (n k : Nat) (h : 0<n) : n+k≤value grow n k := by
  induction k with
  | zero => exact Nat.le_refl _
  | succ k ih => rw [value,expansion];omega

theorem forever (n : Nat) (h : 0<n) : ¬ Halts CTS.next CTS.halted (start grow n) := by
  rw [exhaust]
  rintro ⟨k,e⟩
  have := more n k h
  omega

theorem growth (n k : Nat) (h : 0<n) :
    8*(n+k)≤(queue grow n (clock grow n k)).length := by
  rw [contents,input.length]
  exact Nat.mul_le_mul_left _ (more n k h)

theorem advance (s : Table) (n k j : Nat) :
    value s n (k+j)=value s (value s n k) j := by
  induction j with
  | zero => rfl
  | succ j ih => rw [Nat.add_succ,value,ih,value]

private theorem double (n r : Nat) : next grow (n+2*r)=next grow n+3*r := by
  rw [expansion,expansion];omega

theorem lift (n k r : Nat) : value grow (n+2^k*r) k=value grow n k+3^k*r := by
  induction k generalizing r with
  | zero => rfl
  | succ k ih =>
    rw [Nat.pow_succ,Nat.mul_assoc,value,ih,show 3^k*(2*r)=2*(3^k*r) by
      rw [Nat.mul_left_comm],double,value,Nat.pow_succ]
    rw [Nat.mul_comm (3^k) 3,Nat.mul_assoc]

private theorem odd (k : Nat) : 3^k%2=1 := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Nat.pow_succ];omega

theorem preserve (n k j : Nat) (l : j<k) :
    decision grow (n+2^k) j=decision grow n j := by
  have h : 2^k=2^j*(2^(k-j-1)*2) := by
    rw [←Nat.pow_succ,←Nat.pow_add,show j+(k-j-1+1)=k by omega]
  rw [decision,h,lift,←Nat.mul_assoc,decision]
  congr 1
  apply propext
  omega

theorem flip (n k r : Nat) (h : r%2=1) :
    decision grow (n+2^k*r) k≠decision grow n k := by
  have u : (3^k*r)%2=1 := by rw [Nat.mul_mod,odd,h]
  rw [decision,lift,decision]
  simp only [ne_eq,decide_eq_decide]
  omega

/-- Prescribe the entire first m-bit signature using a single unary seed.
The inductive construction chooses between n and n+2^m at stage m. -/
theorem choose (f : Nat → Bool) (m : Nat) :
    ∃n,0<n ∧ n≤2^m ∧ ∀j<m,decision grow n j=f j := by
  induction m with
  | zero => exact ⟨1,by decide,by decide,by intro j l;omega⟩
  | succ m ih =>
    obtain ⟨n,h,l,e⟩ := ih
    rw [Nat.pow_succ]
    by_cases a : decision grow n m=f m
    · refine ⟨n,h,by omega,fun j hj => ?_⟩
      by_cases w : j=m
      · exact w ▸ a
      exact e j (by omega)
    refine ⟨n+2^m,by omega,by omega,fun j hj => ?_⟩
    by_cases w : j=m
    · subst j
      have g := flip n m 1 (by decide)
      rw [Nat.mul_one] at g
      cases v : decision grow n m <;> cases u : f m <;> simp_all
    rw [preserve _ _ _ (by omega)]
    exact e j (by omega)

private theorem splitOff (d : Nat) (h : 0<d) : ∃k r,d=2^k*r ∧ r%2=1 := by
  induction d using Nat.strongRecOn with
  | ind d ih =>
    by_cases a : d%2=1
    · exact ⟨0,d,by simp,a⟩
    obtain ⟨k,r,e,o⟩ := ih (d/2) (by omega) (by omega)
    refine ⟨k+1,r,?_,o⟩
    rw [Nat.pow_succ,Nat.mul_comm (2^k) 2,Nat.mul_assoc,←e]
    omega

theorem separate (n m : Nat) (h : n<m) : ∃k,decision grow m k≠decision grow n k := by
  obtain ⟨k,r,e,o⟩ := splitOff (m-n) (by omega)
  rw [show m=n+2^k*r by omega]
  exact ⟨k,flip _ _ _ o⟩

theorem aperiodic (n : Nat) (h : 0<n) (u p : Nat) (pos : 0<p) :
    ∃k≥u,decision grow n (k+p)≠decision grow n k := by
  have v := more n u h
  have x : value grow n u<value grow n (u+p) := by
    rw [advance]
    have := more (value grow n u) p (by omega)
    omega
  obtain ⟨j,z⟩ := separate _ _ x
  refine ⟨u+j,by omega,?_⟩
  rw [show u+j+p=u+p+j by omega,decision,decision,advance _ _ (u+p) j,advance _ _ u j]
  exact z

end Rule30.DoubleRelay.Bobbin.Eight
