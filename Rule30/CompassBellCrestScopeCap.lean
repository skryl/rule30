import Rule30.CompassBellCrestScopeMark

/-!
At multiples of eleven the initial cap never recurs, regardless
of all the cells above its high terminal. One final transition
of the shield excludes the two possible initial nine-bit words.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Bell.Crest.Scan.Scope
open Queue.Flare
open Center.Reverse (word crop short)
open Relay (capAt interval)

private def late :=
  (shield 0) ^^^ ((1 <<< 176) ||| (1 <<< 432))

private theorem exits : Fixed 9 (18+39*↑(10:Nat)) (shield 10) late := by decide +kernel

private theorem exitsValid : Valid (18+39*↑(10:Nat)) false 9 (shield 10) late :=
  Queue.Flare.fixed (by decide) exits

private theorem newBits : ∀ v : Fin 512, late.testBit v.val=true →
    v.val%256≠144 ∧ v.val%256≠176 := by decide +kernel

theorem capSignature {x : Row} {n : Nat}
    (h : Socket x (9+22*n)) (c : x (terminal (9+22*n))=true) (k : Nat) :
    Signature (run x (286*k)) (capAt n) (k=0) := by
  have u := (interval n).2
  have p : capAt n%143=123 := by omega
  have a : Base (run x (286*k)) (capAt n) (38+capAt n) :=
    (h.protected c (286*k)).1.phase (by change (18+39*↑(286*k%11:Nat))%143=(38+capAt n)%143;omega)
  apply signature (by omega) (.inr p) a
  · rw [if_pos p]
    have v := (h.protected c (286*k)).2
    rw [show 286*k%11=0 by omega] at v
    have q : ∀ i : Fin 512,(shield 0).testBit i.val=true → i.val%256≠144 := by decide +kernel
    rw [←crop]
    exact q ⟨_,short _ _ 9⟩ v
  rw [fresh,if_pos p]
  cases k with
  | zero =>
    have v := h.read
    rw [c] at v
    exact iff_of_true v rfl
  | succ k =>
    have v := h.protected c (286*(k+1)-1)
    rw [show (286*(k+1)-1)%11=10 by omega] at v
    have z := (v.next exitsValid).2
    rw [show back false=0 from rfl,Int.sub_zero,←run,
      show (286*(k+1)-1).succ=286*(k+1) by omega] at z
    rw [←crop]
    exact iff_of_false (newBits ⟨_,short _ _ 9⟩ z).2 (by omega)

end Rule30.Rotor.Front.Pair.Compass.Bell.Crest.Scan.Scope
