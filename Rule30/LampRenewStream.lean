import Rule30.LampRenewWindow

/-!
The first switch from any start and each successive switch. These
results concern the full stream of physical changes of site four, not
a selected subsequence.
-/
namespace Rule30.Quick.LampRenew.Every

set_option Elab.async false
set_option maxHeartbeats 1500000
set_option maxRecDepth 10000

private theorem edge (f : Nat → Bool) (i n : Nat) (d : f (i+n)≠f i) :
    ∃ j, i≤j ∧ j<i+n ∧ f j≠f (j+1) ∧ ∀ k, i≤k → k≤j → f k=f i := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    cases n with
    | zero => exact (d rfl).elim
    | succ n =>
      by_cases p : ∀ k, i≤k → k≤i+n → f k=f i
      · refine ⟨i+n,by omega,by omega,?_,p⟩
        rw [p (i+n) (by omega) (by omega)]
        exact Ne.symm d
      have z : ∃ k, i≤k ∧ k≤i+n ∧ f k≠f i := by
        apply Classical.byContradiction
        intro q
        exact p (fun k l r => Classical.byContradiction (fun e => q ⟨k,l,r,e⟩))
      obtain ⟨k,l,r,v⟩ := z
      obtain ⟨j,u,w,m⟩ := ih (k-i) (by omega) (by rw [Nat.add_sub_of_le l];exact v)
      exact ⟨j,u,by omega,m⟩

variable {x : Nat}

theorem nextIndex (h : Ready x) (i : Nat) :
    ∃ j, i≤j ∧ j<i+LampNand.bound (!(word x i).testBit 3) ∧
      switch (word x j)=true ∧ ∀ k, i≤k → k≤j → (word x k).testBit 3=(word x i).testBit 3 := by
  obtain ⟨m,l,r,v⟩ := LampNand.recurring (!(word x i).testBit 3) h i
  rw [LampNand.transferOf,Bool.and_eq_true,beq_iff_eq] at v
  have g : (word x (i+(m-i))).testBit 3≠(word x i).testBit 3 := by
    rw [Nat.add_sub_of_le l,v.2]
    cases (word x i).testBit 3 <;> decide
  obtain ⟨j,p,q,b,a⟩ := edge (fun k => (word x k).testBit 3) i (m-i) g
  refine ⟨j,p,by omega,?_,a⟩
  change (word x j).testBit 3 ≠ (word x (j+1)).testBit 3 at b
  rw [word] at b
  simpa [switch] using b

/-- The detector runs on each tick of the same unedited trajectory. -/
def First (u : Row) (t r : Nat) :=
  t≤r ∧ alarm (run u r) ∧ ∀ s, t≤s → s<r → ¬alarm (run u s)

theorem fresh (h : Ready x) (t : Nat) :
    ∃ r, First (row x) t r ∧ r<t+1200 ∧ Change (run (row x) r) ∧
      run (row x) r 4=(word x ((t+7)/8)).testBit 3 := by
  let i := (t+7)/8
  obtain ⟨j,l,p,b,a⟩ := nextIndex h i
  have u : LampNand.bound (!(word x i).testBit 3)≤150 := by
    cases (word x i).testBit 3 <;> decide
  have g := (reports h (8*j)).mpr ⟨j,rfl,b⟩
  refine ⟨8*j,⟨by unfold i at *;omega,g,?_⟩,by unfold i at *;omega,sound h g,?_⟩
  · intro s lo hi e
    obtain ⟨k,rfl,v⟩ := (reports h s).mp e
    have c : i≤k := by unfold i;omega
    change ((word x k).testBit 3 ^^ (word x (k+1)).testBit 3)=true at v
    rw [a k c (by omega),a (k+1) (by omega) (by omega),Bool.xor_self] at v
    contradiction
  rw [h.round]
  exact a j l (Nat.le_refl _)

/-- At each report the very next report has the opposite direction. -/
theorem alternating (h : Ready x) {t : Nat} (p : alarm (run (row x) t)) :
    ∃ s, First (row x) (t+1) s ∧ s≤t+1200 ∧ Change (run (row x) s) ∧
      run (row x) s 4=(!run (row x) t 4) := by
  obtain ⟨i,rfl,d⟩ := (reports h t).mp p
  obtain ⟨s,g,b,c,v⟩ := fresh h (8*i+1)
  rw [show (8*i+1+7)/8=i+1 by omega] at v
  refine ⟨s,g,by omega,c,?_⟩
  have e := (sound h p).old
  rw [←run_add,←Nat.mul_succ,h.round] at e
  exact v.trans e

end Rule30.Quick.LampRenew.Every
