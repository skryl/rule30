import Rule30.DoubleRelayBobbinEightRun

/-! Changing two multiplicities gives a decidable but nonregular
exhaustion test. For an input with n positive records the exact first
empty command, when it exists, is 32n−16. -/
namespace Rule30.DoubleRelay.Bobbin.Eight
set_option Elab.async false

def drain : Table := ⟨1,0,3⟩
def accepts (n : Nat) := n=0 ∨ ∃j,n=2^j

theorem shrink (n : Nat) :
    next drain n=if n%2=0 then n/2 else 3*(n/2) := by
  simp [drain,next]

theorem stable (n k : Nat) (h : 0<n) (q : n%3=0) :
    0<value drain n k ∧ value drain n k%3=0 := by
  induction k with
  | zero => exact ⟨h,q⟩
  | succ k ih =>
    rw [value,shrink]
    split <;> omega

theorem survives (n t : Nat) (h : 0<n) (q : n%3=0) : queue drain n t≠[] := by
  intro e
  obtain ⟨k,u⟩ := (exhaust drain n).mp ⟨t,e⟩
  have := (stable n k h q).1
  omega

private theorem odd (n : Nat) (h : 1<n) (q : n%2≠0) : ¬accepts n := by
  rintro (a|⟨j,a⟩)
  · omega
  cases j with
  | zero => simp at a;omega
  | succ j => rw [Nat.pow_succ] at a;omega

private theorem halves (n : Nat) (q : n%2=0) : accepts n ↔ accepts (n/2) := by
  constructor
  · rintro (a|⟨j,a⟩)
    · exact Or.inl (by omega)
    cases j with
    | zero => simp at a;omega
    | succ j =>
      rw [Nat.pow_succ] at a
      exact Or.inr ⟨j,by omega⟩
  rintro (a|⟨j,a⟩)
  · exact Or.inl (by omega)
  exact Or.inr ⟨j+1,by rw [Nat.pow_succ];omega⟩

theorem firstEmpty (n t : Nat) :
    queue drain n t=[] ↔ accepts n ∧ 32*n≤t+16 := by
  induction n using Nat.strongRecOn generalizing t with
  | ind n ih =>
    by_cases z : n=0
    · subst n
      simp [blank,accepts]
    by_cases l : t<16*n
    · exact iff_of_false (live _ _ _ l) (by omega)
    have e : queue drain n t=queue drain (next drain n) (t-16*n) := by
      rw [←after,Nat.add_sub_of_le (by omega)]
    rw [e,shrink]
    split
    next h =>
      rw [ih (n/2) (by omega),halves n h]
      apply and_congr_right
      intro _
      omega
    next h =>
      by_cases u : n=1
      · subst n
        rw [show 3*(1/2)=0 from rfl,blank]
        exact iff_of_true rfl ⟨Or.inr ⟨0,rfl⟩,by omega⟩
      exact iff_of_false (survives _ _ (by omega) (by omega)) (fun g => odd n (by omega) h g.1)

theorem halts (n : Nat) :
    Halts CTS.next CTS.halted (start drain n) ↔ accepts n := by
  constructor
  · rintro ⟨t,e⟩
    exact ((firstEmpty n t).mp e).1
  exact fun h => ⟨32*n,(firstEmpty n _).mpr ⟨h,by omega⟩⟩

/-- Every pair of different record counts can be distinguished by
appending further copies of the same record. -/
theorem distinguish (m n : Nat) (h : m<n) :
    ∃k,Halts CTS.next CTS.halted (start drain (m+k)) ∧
       ¬Halts CTS.next CTS.halted (start drain (n+k)) := by
  have tw (u : Nat) : u<2^u := by
    induction u with
    | zero => decide
    | succ u ih => rw [Nat.pow_succ];omega
  have l := tw n
  refine ⟨2^n-m, (halts _).mpr (Or.inr ⟨n,by omega⟩),?_⟩
  rw [halts]
  rintro (e|⟨j,e⟩)
  · omega
  by_cases a : j≤n
  · have := Nat.pow_le_pow_right (by decide : 0<2) a
    omega
  have g := Nat.pow_le_pow_right (by decide : 0<2) (show n+1≤j by omega)
  rw [Nat.pow_succ] at g
  omega

end Rule30.DoubleRelay.Bobbin.Eight
