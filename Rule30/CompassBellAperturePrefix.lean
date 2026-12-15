import Rule30.CompassBellApertureTape
import Rule30.CompassBellApertureRelay

/-!
For one pass, extending a prefix of m bits by T more bits suffices
to determine the next m. The proof applies to an arbitrary infinite
tape. All finite checks use the low bit for site zero.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Bell.Aperture

def Matches (w : Tape) (m x : Nat) := ∀ i<m, w i=x.testBit i

variable {w : Tape} {m k x y n T : Nat}

theorem sweep_agrees (t : Nat) {v : Tape} (h : ∀ i<m+2*t, w i=v i) :
    ∀ i<m, sweep t w i=sweep t v i := by
  induction t generalizing m with
  | zero =>
    intro i a
    exact h _ (by omega)
  | succ t ih =>
    have g := ih (m:=m+2) (by intro i a; exact h i (by omega))
    intro i a
    rw [sweep,sweep,update,update,g i (by omega),g (i+1) (by omega),g (i+2) (by omega)]

theorem advance_agrees {v : Tape} (h : ∀ i<m+T, w i=v i) :
    ∀ i<m, advance T w i=advance T v i := by
  apply sweep_agrees
  intro i a
  rw [prepared,prepared]
  split
  · rfl
  exact h _ (by omega)

theorem Matches.extend (a : Matches w m x) (b : x<2^m) (T : Nat) :
    ∃ j : Fin (2^T), Matches w (m+T) (2^m*j.val+x) := by
  let v : Tape := fun i => w (m+i)
  refine ⟨⟨Plan.Packed.pack v T,Plan.Packed.pack_lt v T⟩,?_⟩
  intro i h
  rw [Nat.testBit_two_pow_mul_add _ b]
  split
  · exact a _ (by omega)
  rw [Plan.Packed.pack_bit,decide_eq_true (show i-m<T by omega),Bool.true_and]
  simp only [v,show m+(i-m)=i by omega]

theorem Matches.step (a : Matches w m x) (b : x<2^m) (c : k≤m)
    (check : ∀ j : Fin (2^T), next T (2^m*j.val+x)%2^k=y) :
    Matches (advance T w) k y := by
  obtain ⟨j,h⟩ := a.extend b T
  intro i hi
  have r := advance_agrees (m:=m) (T:=T) (v:=literal (2^m*j.val+x)) h i (by omega)
  rw [written] at r
  rw [r,←check j,Nat.testBit_mod_two_pow,decide_eq_true hi,Bool.true_and]
  rfl

theorem Matches.test (a : Matches w m x) (h : 2≤m) :
    Test w ↔ x.testBit 0=false ∧ x.testBit 1=false := by
  rw [Test,a 0 (by omega),a 1 (by omega)]

theorem Begins.cons (off : ¬Test w) (b : Begins T (advance T w) n) : Begins T w (n+1) := by
  rw [Nat.add_comm]
  have wait : Waiting T w 1 := by
    intro j h
    rw [show j=0 by omega,word]
    exact off
  exact wait.append b

end Rule30.Rotor.Front.Pair.Compass.Bell.Aperture
