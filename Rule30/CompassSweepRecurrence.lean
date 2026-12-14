import Rule30.CompassSweepCascade

/-!
A write at j creates a mismatch there. No subsequent write at j
is possible until j+1 has been selected. Recurrence of zero thus
implies recurrence of every address.
-/

namespace Rule30.Rotor.Front.Pair.Compass.Sweep

theorem persists {n j : Nat} (v : mismatch n j=true) (h : target n≠j+1) :
    mismatch (step n) j=true := by
  have a : j≠target n := by
    intro e
    rw [e,equal] at v
    contradiction
  rw [alters,v,decide_eq_false a,decide_eq_false (Ne.symm h)]
  rfl

theorem repair {n j : Nat} (v : mismatch n j=true) {m : Nat}
    (a : target (label n m)=j) : ∃ i, i<m ∧ target (label n i)=j+1 := by
  induction m generalizing n with
  | zero => rw [base] at a;rw [←a,equal] at v;contradiction
  | succ m ih =>
    by_cases h : target n=j+1
    · exact ⟨0,Nat.succ_pos _,h⟩
    obtain ⟨i,u,w⟩ := ih (persists v h) a
    exact ⟨i+1,by omega,w⟩

theorem again (n j : Nat) : ∃ m, target (label n m)=j := by
  induction j generalizing n with
  | zero => exact first n
  | succ j ih =>
    obtain ⟨a,h⟩ := ih n
    obtain ⟨b,u⟩ := ih (step (label n a))
    have v := creates (label n a)
    rw [h] at v
    obtain ⟨c,_,w⟩ := repair v u
    exact ⟨a+1+c,by rw [plus,succ,w]⟩

theorem repeated (n j t : Nat) : ∃ m, t<m ∧ target (label n m)=j := by
  obtain ⟨u,e⟩ := again (label n (t+1)) j
  exact ⟨t+1+u,by omega,by rw [plus,e]⟩

theorem fresh {n b : Nat} (h : blank n b) :
    ∃ m, blank (label n m) b ∧ target (label n m)=b := by
  obtain ⟨m,u⟩ := again n b
  induction m generalizing n with
  | zero => exact ⟨0,h,u⟩
  | succ m ih =>
    by_cases v : target n=b
    · exact ⟨0,h,v⟩
    have := bound h
    obtain ⟨k,a,w⟩ := ih (under h (by omega)) u
    exact ⟨k+1,a,w⟩

end Rule30.Rotor.Front.Pair.Compass.Sweep
