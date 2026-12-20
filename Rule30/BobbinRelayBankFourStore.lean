import Rule30.BobbinRelayBankFourProbe

/-!
Every group element can occupy each of the expanding addresses. When
the conditional flags are fixed, two fresh bits per command are still
free, and the earlier data have no effect on the physical placement of
the common continuation.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Bank.Four
open Pulse
set_option Elab.async false

/-- A live command then two identical fixed probes. -/
def marked (w : Tape) : Tape := fun j => if j%3=0 then w (j/3) else test

theorem block (w : Tape) (j : Nat) :
    marked w (3*j) = w j ∧ marked w (3*j+1) = test ∧ marked w (3*j+2) = test := by
  unfold marked
  rw [if_pos (by omega),if_neg (by omega),if_neg (by omega),
    show 3*j/3=j by omega]
  exact ⟨rfl,rfl,rfl⟩

theorem collapse (w : Tape) (i d : Nat) :
    fold (marked w) (3*i) (3*d+1) = fold w i (d+1) := by
  induction d generalizing i with
  | zero =>
    rw [Nat.mul_zero,fold.eq_2,fold.eq_1,(block w i).1,fold.eq_2,fold.eq_1]
  | succ d ih =>
    rw [show 3*(d+1)+1=3+(3*d+1) by omega,multiply (marked w) (3*i) 3,
      show 3*i+3=3*(i+1) by omega,ih,fold.eq_2 (marked w) (3*i),
      fold.eq_2 (marked w) (3*i+1),fold.eq_2 (marked w) (3*i+2),fold.eq_1,
      (block w i).1,(block w i).2.1,(block w i).2.2,
      show product test (product test idOp) = idOp by decide,(neutral _).2,fold.eq_2 w i]

def word (x : Row) (w : Tape) (i n : Nat) :=
  glimpsed x (marked w) (3*i) (3*n)

theorem stored (w : Tape) (x : Row) {i n : Nat} (le : i ≤ n)
    (h : Reads x (marked w) (3*n+1)) : word x w i n = fold w i (n+1-i) := by
  rw [word,exposed _ _ (show 3*i ≤ 3*n by omega) (block w n).2.1
      (h _ _ (by omega) (by omega)) (h _ _ (by omega) (by omega)),
    show 3*n+1-3*i=3*(n-i)+1 by omega,collapse,show n-i+1=n+1-i by omega]

theorem finiteWord (w : Tape) {i n N : Nat} (le : i ≤ n) (h : n < N) :
    word (program (marked w) (3*N)) w i n = fold w i (n+1-i) :=
  stored _ _ le (fun _ _ l _ => finite _ l (by omega))

theorem infiniteWord (w : Tape) {i n : Nat} (le : i ≤ n) :
    word (feed (marked w)) w i n = fold w i (n+1-i) :=
  stored _ _ le (fun _ _ l _ => forever _ l)

theorem updateWord (w : Tape) (x : Row) {i n : Nat} (le : i ≤ n)
    (h : Reads x (marked w) (3*(n+1)+1)) :
    word x w i (n+1) = product (word x w i n) (word x w (n+1) (n+1)) := by
  rw [stored w x (show i ≤ n+1 by omega) h,stored w x le
      (fun j k l r => h j k l (by omega)),stored w x (Nat.le_refl _) h,
    show n+1+1-i=n+1-i+1 by omega,multiply w i (n+1-i) 1,
    show i+(n+1-i)=n+1 by omega,show n+1+1-(n+1)=1 by omega]

/-- Supply arbitrary target contents by taking right differences.
This is a capacity witness. The ordinary update accepts arbitrary
commands directly, without differencing or an input-dependent probe. -/
def load (a : Tape) (n : Nat) : Tape := fun i =>
  if i=n then a i else product (a i) (inverse (a (i+1)))

theorem fill (a : Tape) (n i d : Nat) (sum : i+d=n) :
    fold (load a n) i (d+1) = a i := by
  induction d generalizing i with
  | zero =>
    rw [fold.eq_2,fold.eq_1,(neutral _).2,load,if_pos (by omega)]
  | succ d ih =>
    rw [fold.eq_2,ih (i+1) (by omega),load,if_neg (by omega),
      associative,(cancellation _).1,(neutral _).2]

theorem full (a : Tape) {n N : Nat} (h : n < N) (i : Nat) (le : i ≤ n) :
    word (program (marked (load a n)) (3*N)) (load a n) i n = a i := by
  rw [finiteWord _ le h,show n+1-i=n-i+1 by omega]
  exact fill _ _ _ _ (by omega)

/-- For a common set of conditional flags all command ports coincide.
Changing any finite operand prefix keeps a common right-hand instruction
stream literally unchanged. -/
theorem patch (w v : Tape) (k : Nat) (flags : ∀ i, (w i).2.2=(v i).2.2)
    (tail : ∀ i ≥ k, w i = v i) :
    (∀ i, port (marked w) i = port (marked v) i) ∧
    ∀ j, j < 3 ∨ port (marked w) (3*k) ≤ j → feed (marked w) j = feed (marked v) j := by

  apply Deck.patch
  · intro i
    change size (marked w i) = size (marked v i)
    unfold size marked
    split <;> first | rfl | rw [flags]
  intro i hi
  have equal : marked w i=marked v i := by
    unfold marked
    split
    · exact tail _ (by omega)
    rfl
  exact congrArg tile equal

end Rule30.ForwardLoom.Bobbin.Relay.Bank.Four
