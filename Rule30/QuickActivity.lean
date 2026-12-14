import Rule30.StripClock
import Rule30.QuickMemory

/-!
The physical sum channel cannot stay quiet or stay high. In any
seventeen rounds it contains a transfer of the fourth data cell.
No nine consecutive rounds can all signal a sum. Both bounds are tight.
-/
namespace Rule30.Quick
open StripBits

def transfer (x : Nat) := enable x && !augend x && addend x
def pulse (x : Nat) := enable x && (augend x ^^ addend x)

def avoids (high : Bool) (x : Nat) :=
  if high then pulse x else !transfer x

theorem transfer_high (x : Nat) (l : transfer x = true) : pulse x = true := by
  simp [transfer] at l
  simp [pulse,l]

private theorem first {x : Nat} (hx : Ready x) (high : Bool) (h : Nat)
    (no : avoids high x = true) (t : Nat) (phase : t%8=0) :
    Has (allowed high h t) (frame (row x) 0 h) := by
  have e (k : Nat) (l : k<5) :
      frame (row x) 0 h ((h+(k+1))%13)=x.testBit k := by
    rw [site _ _ _ _ (by omega),show ((0+(k+1):Nat):Int)=1+↑k by omega]
    exact right 0 x k
  have z : frame (row x) 0 h (h%13) = true := by
    simpa using (site (row x) 0 h 0 (by decide)).trans (show row x (↑(0+0:Nat))=true by rfl)
  have v : (x.testBit 0 || !x.testBit 2)=true := by
    cases a : x.testBit 0
    · rw [hx.2 a];rfl
    rfl
  unfold Has allowed
  simp only [phase, if_neg (by decide : (0:Nat)≠7), if_neg (by decide : ¬(0:Nat)≠0)]
  cases high <;>
    simp only [Bool.false_eq_true,↓reduceIte,Nat.testBit_and,Nat.testBit_or,Nat.testBit_xor,
      full,mask_bit,z,e 0 (by decide),e 1 (by decide),e 2 (by decide),e 3 (by decide),
      e 4 (by decide),hx.1,Bool.xor_self,Bool.true_and,Bool.true_xor,Bool.not_false,
      v] <;> exact no

variable {x : Nat}

private theorem checkAt (a : Ready x) (high : Bool) (h t : Nat)
    (no : t%8=0 → avoids high (word x (t/8)) = true) :
    Has (allowed high h t) (frame (run (row x) t) 0 h) := by
  by_cases phase : t%8=0
  · have r : run (row x) t = row (word x (t/8)) := by
      simpa only [show 8*(t/8)=t by omega] using a.round (t/8)
    rw [r]
    exact first (a.stable (t/8)) high h (no phase) t phase
  have b : run (row x) t 0 = clock t := by
    have eq := a.phase (t/8) (t%8) (by omega)
    rw [show 8*(t/8)+t%8=t by omega] at eq
    rw [eq,center,clock,clock,Nat.mod_mod]
  have e : frame (run (row x) t) 0 h (h%13) = clock t := by
    simpa using (site (run (row x) t) 0 h 0 (by decide)).trans (by simpa using b)
  simp only [Has,allowed,if_pos phase]
  split <;> simp [Nat.testBit_xor,mask_bit,full,e,clock, *]

private theorem validTrial (a : Ready x) (high : Bool) (t h : Nat)
    (no : ∀ i, 8*i ≤ t+h → avoids high (word x i) = true) :
    Covers (run (row x) t) 0 h (trial high t h) := by
  induction h generalizing t with
  | zero =>
    exact ⟨checkAt a high 0 t (fun _ => no _ (by omega)),trivial⟩
  | succ h ih =>
    exact ⟨checkAt a high _ _ (fun _ => no _ (by omega)),
      ih (t+1) (fun i hi => no _ (by omega))⟩

private theorem trial_size (high : Bool) (t h : Nat) : (trial high t h).length=h+1 := by
  induction h generalizing t with
  | zero => rfl
  | succ h ih => rw [trial,List.length_cons,ih]

theorem Ready.loading (a : Ready x) : ∃ i < 17, transfer (word x i) = true := by
  apply Classical.byContradiction
  intro no
  have cov := validTrial a false 0 128 (fun i hi => by
    have e : transfer (word x i) ≠ true := fun eq => no ⟨i,by omega,eq⟩
    simpa [avoids] using e)
  exact cov.sound (by simp [trial_size]) 2 12 load_limit

theorem Ready.missing (a : Ready x) : ∃ i < 9, pulse (word x i) = false := by
  apply Classical.byContradiction
  intro no
  have cov := validTrial a true 0 64 (fun i hi => by
    have e : pulse (word x i) ≠ false := fun eq => no ⟨i,by omega,eq⟩
    simpa [avoids] using e)
  exact cov.sound (by simp [trial_size]) 4 3 high_limit

theorem word_add (x n m : Nat) : word x (n+m) = word (word x n) m := by
  induction m with
  | zero => rfl
  | succ m ih => rw [←Nat.add_assoc, word,word,ih]

theorem Ready.ongoing (a : Ready x) (n : Nat) :
    (∃ i, n ≤ i ∧ i < n+17 ∧ transfer (word x i) = true ∧
      sum.fires (run (row x) (8*i+6))) ∧
    (∃ i, n ≤ i ∧ i < n+9 ∧ ¬sum.fires (run (row x) (8*i+6))) := by
  constructor
  · obtain ⟨i,b,e⟩ := (a.stable n).loading
    refine ⟨n+i,by omega,by omega,by rw [word_add,e],?_⟩
    rw [a.sums _ _ (by decide),word_add]
    exact ⟨rfl,transfer_high _ e⟩
  · obtain ⟨i,b,e⟩ := (a.stable n).missing
    refine ⟨n+i,by omega,by omega,?_⟩
    rw [a.sums _ _ (by decide),word_add]
    exact fun h => Bool.noConfusion (e.symm.trans h.2)


def late := 0x4cb3f1163
def busy := 0x95aebb

theorem late_pattern : Ready late ∧ (∀ n : Fin 16, pulse (word late n.val) = false) ∧
    transfer (word late 16) = true := by decide +kernel

theorem busy_pattern : Ready busy ∧ (∀ n : Fin 8, pulse (word busy n.val) = true) ∧
    pulse (word busy 8) = false := by decide +kernel

/-- Both window lengths in ongoing are attained. -/
theorem sharp :
    (∀ t < 134, ¬sum.fires (run (row late) t)) ∧
    sum.fires (run (row late) 134) ∧
    (∀ i < 8, sum.fires (run (row busy) (8*i+6))) ∧
    ¬sum.fires (run (row busy) 70) := by
  obtain ⟨l,a,b⟩ := late_pattern
  obtain ⟨h,c,d⟩ := busy_pattern
  refine ⟨?_,(l.sums 16 6 (by decide)).mpr ⟨rfl,transfer_high _ b⟩,?_,?_⟩
  · intro t lt fire
    rw [show t=8*(t/8)+t%8 by omega,l.sums _ _ (by omega)] at fire
    have e := a ⟨t/8,by omega⟩
    exact Bool.noConfusion (e.symm.trans fire.2)
  · intro i hi
    exact (h.sums i 6 (by decide)).mpr ⟨rfl,c ⟨i,hi⟩⟩
  · intro fire
    exact Bool.noConfusion (d.symm.trans ((h.sums 8 6 (by decide)).mp fire).2)

end Rule30.Quick
