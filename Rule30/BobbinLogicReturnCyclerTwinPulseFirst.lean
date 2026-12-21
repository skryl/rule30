import Rule30.BobbinLogicReturnCyclerTwinPulseCall

/-! The external test samples the first command in each designated
front bank. Before a change, every command in every earlier bank
executes rule 2. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Return.Cycler.Twin.Pulse
set_option Elab.async false

def first (k n t : Nat) (d : Digit) : Prop :=
  d≠2 ∧ (∀j<t,∀i<k,calls (sourceWord k n) j i 2) ∧ ∀i<k,calls (sourceWord k n) t i d

def detects : Prop := ∀n,0<n → ∃t,¬quiet n t

theorem earlier (k n t : Nat) (b : width t ∣ n) :
    ∀j<t,∀i<k,calls (sourceWord k n) j i 2 := by
  intro j a i h
  have z : width j ∣ n := (tracks k n j).mp fun u l => (tracks ..).mpr b u (Nat.lt_trans l a)
  obtain ⟨m,rfl⟩ := z
  have c := (tracks k _ _).mpr b j a
  rw [sampled] at c
  rw [←c]
  exact issued h _ _

theorem trigger {t : Nat} (k m : Nat)
    (a : delta (profile t).labels≠0) (b : ¬5 ∣ m) :
    first k (width t*m) t (2+phase m*delta (profile t).labels) := by
  have g : 2+phase m*delta (profile t).labels=phaseOut t m+1 := by
    exact (show ∀q : Digit,2+q=1+q+1 by decide) _
  rw [g]
  refine ⟨?_,earlier _ _ _ (Nat.dvd_mul_right ..),fun _ j => issued j _ _⟩
  intro e
  have q := ((show ∀d : Digit,d+1=2 ↔ d=1 by decide) (phaseOut t m)).mp e
  apply b
  have r := (returns (profile t).labels m).mp (by rw [write];exact q)
  rw [stepSize,if_neg a] at r
  exact r

theorem event {n t : Nat} (k : Nat) (b : quiet n t) (g : ¬quiet n (t+1)) :
    ∃d,first k n t d := by
  obtain ⟨m,rfl⟩ := (test n t).mp b
  rw [test,stride] at g
  have u : ¬stepSize (profile t).labels ∣ m := fun h => g (Nat.mul_dvd_mul_left _ h)
  unfold stepSize at u
  split at u
  · exact False.elim (u (Nat.one_dvd _))
  rename_i a
  exact ⟨_,trigger _ _ a u⟩

theorem finds (a : detects) {n : Nat} (b : 0<n) (k : Nat) : ∃t d,first k n t d := by
  obtain ⟨t,g⟩ := a n b
  clear a
  induction t with
  | zero => exact False.elim (g rfl)
  | succ t ih =>
    by_cases h : quiet n t
    · exact ⟨t,event k h g⟩
    exact ih h

theorem zero (k t : Nat) : ∀i<k,calls (sourceWord k 0) t i 2 :=
  earlier k 0 (t+1) (Nat.dvd_zero _) _ (Nat.lt_succ_self _)

theorem character (k : Nat) (a : 0<k) :
    detects ↔ ∀n,0<n → ∃t d,first k n t d := by
  refine ⟨fun b _ h => finds b h k,?_⟩
  intro g n h
  obtain ⟨t,d,r,l,j⟩ := g n h
  refine ⟨t+1,?_⟩
  intro e
  exact r ((j 0 a).1.symm.trans (earlier k n _ ((test ..).mp e) _ (Nat.lt_succ_self _) 0 a).1)

end Rule30.ForwardLoom.Bobbin.Fifo.Return.Cycler.Twin.Pulse
