import Rule30.CompassRadixGuard

/-!
A physical promotion skips the first zero, leaving the terminal
address and its upper operand unchanged. The two phase advances
on either side of the recursive call coincide.
-/

namespace Rule30.Rotor.Front.Pair.Compass.Radix
open Gray (index)

theorem promote {w n j k : Nat} (h : j=index n) (g : terminal w n k) (p : j<k) :
    terminal w (n+2^j) k := by
  have eq (i : Nat) (u : j<i) : eligible w (n+2^j) i ↔ eligible w n i := by
    simp only [eligible,Gray.bit,Gray.bitShift h,decide_eq_false (show i≠j by omega),
      decide_eq_false (show i+1≠j by omega),decide_eq_false (show i+1+1≠j by omega),
      Bool.xor_false]
  refine ⟨(eq k p).mpr g.1,?_⟩
  intro i hi e
  by_cases a : j<i
  · exact g.2 i hi ((eq i a).mp e)
  have u := (Gray.promoted h).1
  have f := Sweep.small (n:=n+2^j) (i:=i) (by omega)
  rw [e.1] at f;contradiction

theorem divisible {n j k : Nat} (h : j=index n) (p : j<k) :
    2^(j+1) ∣ write (n+2^j) k := by
  have a := (Gray.promoted h).1
  apply Nat.dvd_of_mod_eq_zero
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_mod_two_pow]
  by_cases v : i<j+1
  · rw [flip,decide_eq_true v,decide_eq_true (by omega),Sweep.small (by omega)];simp
  rw [decide_eq_false v];simp

theorem restore {n j k : Nat} (h : j=index n) (p : j<k) :
    write n k=write (n+2^j) k+2^j := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Turn.binary (divisible h p),flip,flip,Gray.bitShift h]
  exact (show ∀ a b c : Bool, (a ^^ b)=(((a ^^ c) ^^ b) ^^ c) by decide) _ _ _

theorem command {w k : Nat} {motive : Nat → Prop}
    (last : ∀ n, k=index n → terminal w n k → motive n)
    (next : ∀ n j, j=index n → j<k → terminal w n k → motive (n+2^j) → motive n)
    (n : Nat) (h : terminal w n k) : motive n := by
  have a (r n : Nat) (g : terminal w n k) (p : k-index n≤r) : motive n := by
    induction r generalizing n with
    | zero =>
      have := begins g
      exact last n (by omega) g
    | succ r ih =>
      by_cases u : k=index n
      · exact last n u g
      have := begins g
      have v := (Gray.promoted (show index n=index n from rfl)).1
      have s : index n<k := by omega
      exact next n _ rfl s g (ih _ (promote rfl g s) (by omega))
  exact a _ n h (Nat.le_refl _)

theorem progress {w n k : Nat} (h : terminal w n k) : n<write n k := by
  refine command (motive:=fun n => n<write n k) ?_ ?_ n h
  · intro m f _;rw [finish f];omega
  intro m j f p _ ih
  have := Nat.two_pow_pos j
  rw [restore f p];omega

theorem strict {w n v : Nat} (h : moves w n v) : n<v := by
  obtain ⟨k,u,rfl⟩ := h
  exact progress u

end Rule30.Rotor.Front.Pair.Compass.Radix
