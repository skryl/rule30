import Rule30.QuickTransfer

/-!
The first-return map of the stationary eight-tick clock.
Each step starts at an actual transfer and ends at the next one.
The duration is measured on the orbit and need not be supplied as input.
-/
namespace Rule30.Quick.Return

abbrev AtPort (x : Nat) := Ready x ∧ transfer x=true

def skip (x : Nat) : Nat → Nat
  | 0 => 0
  | k+1 => if transfer x then 0 else skip (Quick.next x) k+1

def delay (x : Nat) := skip x 16
def locate (x : Nat) := word x (delay x)

def span (x : Nat) := 1 + delay (Quick.next x)
def jump (x : Nat) := locate (Quick.next x)

private theorem first {x n : Nat} (h : ∃ i ≤ n, transfer (word x i)=true) :
    skip x n≤n ∧ transfer (word x (skip x n))=true ∧
      ∀ j < skip x n, transfer (word x j)=false := by
  induction n generalizing x with
  | zero =>
    obtain ⟨i,k,t⟩ := h
    have : i=0 := by omega
    subst i;exact ⟨Nat.le_refl _,t,by simp [skip]⟩
  | succ n ih =>
    rw [skip]
    by_cases e : transfer x=true
    · simp [e,word]
    rw [if_neg e]
    have u : ∀ i, word x (i+1)=word (Quick.next x) i := fun i => by
      rw [Nat.add_comm,word_add];rfl
    obtain ⟨i,k,t⟩ := h
    cases i with
    | zero => exact (e t).elim
    | succ i =>
      rw [u] at t
      obtain ⟨a,b,c⟩ := ih (x:=Quick.next x) ⟨i,by omega,t⟩
      refine ⟨by omega, by rw [u];exact b, ?_⟩
      rintro (_|j) hj
      · simpa only [word] using Bool.eq_false_iff.mpr e
      rw [u];exact c _ (by omega)

theorem seek {x : Nat} (r : Ready x) :
    delay x≤16 ∧ AtPort (locate x) ∧ ∀ j < delay x, transfer (word x j)=false := by
  obtain ⟨i,k,h⟩ := r.loading
  obtain ⟨a,b,c⟩ := first (n:=16) (x:=x) ⟨i,by omega,h⟩
  exact ⟨a,⟨r.stable _,b⟩,c⟩

theorem word_jump (x : Nat) : jump x = word x (span x) := by
  rw [span,word_add];rfl

theorem returns {x : Nat} (r : Ready x) :
    1 ≤ span x ∧ span x ≤ 17 ∧ AtPort (jump x) ∧
      ∀ j, 0<j → j<span x → transfer (word x j)=false := by
  obtain ⟨d,p,f⟩ := seek r.next
  unfold span jump
  refine ⟨by omega,by omega,p,?_⟩
  intro j a b
  rw [show j=1+(j-1) by omega,word_add]
  exact f _ (by omega)

private theorem cancel {x y : Nat} (r : AtPort x) (s : AtPort y)
    (h : jump x=jump y) (le : span y≤span x) : x=y := by
  have e : word x (span x-span y)=y := by
    apply faithful (span y)
    rw [←word_add,Nat.sub_add_cancel le,←word_jump,←word_jump,h]
  by_cases z : span x=span y
  · rw [z,Nat.sub_self,word] at e;exact e
  have hy := (returns s.1).1
  have f := (returns r.1).2.2.2 (span x-span y) (by omega) (by omega)
  rw [e,s.2] at f;contradiction

/-- The new word determines its predecessor even without the elapsed time. -/
theorem injective {x y : Nat} (r : AtPort x) (s : AtPort y)
    (h : jump x=jump y) : x=y := by
  cases Nat.le_total (span y) (span x) with
  | inl le => exact cancel r s h le
  | inr le => exact (cancel s r h.symm le).symm

def visit (x : Nat) : Nat → Nat
  | 0 => x
  | n+1 => jump (visit x n)

def rounds (x : Nat) : Nat → Nat
  | 0 => 0
  | n+1 => rounds x n + span (visit x n)

theorem live {x : Nat} (r : AtPort x) (n : Nat) : AtPort (visit x n) := by
  induction n with
  | zero => exact r
  | succ n ih => exact (returns ih.1).2.2.1

theorem history {x y : Nat} (r : AtPort x) (s : AtPort y)
    (n : Nat) (h : visit x n=visit y n) : x=y := by
  induction n with
  | zero => exact h
  | succ n ih => exact ih (injective (live r n) (live s n) h)

theorem exact_word (x n : Nat) : visit x n=word x (rounds x n) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [visit,rounds,word_add,word_jump,ih]

theorem duration {x : Nat} (r : AtPort x) (n : Nat) :
    n≤rounds x n ∧ rounds x n≤17*n := by
  induction n with
  | zero => simp [rounds]
  | succ n ih =>
    obtain ⟨a,b,_⟩ := returns (live r n).1
    rw [rounds];omega

theorem length {x k : Nat} (h : Watched.Top x k) (n : Nat) :
    Watched.Top (visit x n) (k+8*rounds x n) := by
  rw [exact_word];exact grows h _

end Rule30.Quick.Return
