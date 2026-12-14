import Rule30.CompassRadixTrace

/-!
Concatenating a low Gray field to the rank of a high word.
A change to the high parity with no change to the field reverses
every binary bit of the field.
-/

namespace Rule30.Rotor.Front.Pair.Compass.Radix
open Gray (gray)
open Plan.Packed (pack pack_bit)

def join (s : Nat) (f : Nat → Bool) (h : Nat) :=
  Gray.undo (pack f s ||| (gray h <<< s))

theorem low (s : Nat) (f : Nat → Bool) (h : Nat) {i : Nat} (e : i<s) :
    (gray (join s f h)).testBit i=f i := by
  rw [join,Gray.restored,Nat.testBit_or,pack_bit,Nat.testBit_shiftLeft]
  simp [e,Nat.not_le_of_gt e]

theorem high (s : Nat) (f : Nat → Bool) (h i : Nat) :
    (gray (join s f h)).testBit (s+i)=(gray h).testBit i := by
  rw [join,Gray.restored,Nat.testBit_or,pack_bit,Nat.testBit_shiftLeft]
  simp [Nat.add_sub_cancel_left,Nat.not_lt_of_ge (Nat.le_add_right s i)]

theorem remove (s : Nat) (f : Nat → Bool) (h : Nat) :
    join s f h >>> s=h := by
  apply Gray.unique
  apply Nat.eq_of_testBit_eq
  intro i
  have a := high s f h i
  rw [Gray.bit,Nat.add_assoc] at a
  rw [Gray.bit,Nat.testBit_shiftRight,Nat.testBit_shiftRight,a]

theorem shift (s : Nat) (f : Nat → Bool) (h i : Nat) :
    (join s f h).testBit (s+i)=h.testBit i := by
  rw [←Nat.testBit_shiftRight,remove]

theorem reverse (s : Nat) (f : Nat → Bool) {h v : Nat}
    (p : v.testBit 0=(!h.testBit 0)) {i : Nat} (u : i≤s) :
    (join s f v).testBit i=(!(join s f h).testBit i) := by
  have e (r i : Nat) (b : i+r=s) :
      (join s f v).testBit i=(!(join s f h).testBit i) := by
    induction r generalizing i with
    | zero => rw [show i=s+0 by omega,shift,shift,p]
    | succ r ih =>
      have a := low s f h (i:=i) (by omega)
      have c := low s f v (i:=i) (by omega)
      have x := c.trans a.symm
      rw [Gray.bit,Gray.bit,ih (i+1) (by omega)] at x
      exact (show ∀ a b c : Bool, (a ^^ (!c))=(b ^^ c) → a=(!b) by decide) _ _ _ x
  exact e (s-i) i (by omega)

theorem blank (s : Nat) :
    join s (fun _ => false) 0=0 := by
  apply Gray.unique
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases u : i<s
  · rw [low _ _ _ u];simp [gray]
  rw [show i=s+(i-s) by omega,high];simp [gray]

end Rule30.Rotor.Front.Pair.Compass.Radix
