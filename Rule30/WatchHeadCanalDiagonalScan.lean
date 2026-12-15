import Rule30.WatchHeadCanalDiagonalMask

/-! Translate the bit-packed tests to statements over consecutive
ordinary times. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Frontier.Diagonal
open Ruler (frame)
open Flare.Coast
open Center.Reverse (word short)
open Watched.Control.Motion.Vault.Ray (hop)
set_option exponentiation.threshold 1024
set_option maxRecDepth 3200

theorem spinAt {m i d : Nat} (h : m<2^533) (a : i<533) (b : d<533) :
    (spin m d).testBit i=m.testBit ((i+d)%533) := by
  rw [spin,Nat.testBit_mod_two_pow,decide_eq_true a,Bool.true_and,Nat.testBit_shiftRight,
    Nat.testBit_or,Nat.testBit_shiftLeft]
  by_cases c : d+i<533
  · rw [decide_eq_false (show ¬d+i≥533 by omega),Bool.false_and,Bool.or_false,
      show (i+d)%533=d+i by omega]
  rw [decide_eq_true (show d+i≥533 by omega),Bool.true_and,
    Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le h
      (Nat.pow_le_pow_right (by decide) (by omega))),Bool.false_or,
    show (i+d)%533=d+i-533 by omega]

theorem spinYes {m i d : Nat} (a : i<533) (b : d<533)
    (e : m.testBit ((i+d)%533)=true) : (spin m d).testBit i=true := by
  rw [spin,Nat.testBit_mod_two_pow,decide_eq_true a,Bool.true_and,Nat.testBit_shiftRight,
    Nat.testBit_or,Nat.testBit_shiftLeft,Bool.or_eq_true]
  by_cases c : d+i<533
  · left
    rwa [show d+i=(i+d)%533 by omega]
  right
  rwa [decide_eq_true (show d+i≥533 by omega),Bool.true_and,
    show d+i-533=(i+d)%533 by omega]


theorem scan {m n : Nat} {i : Int}
    (h : ∀ k : Nat, k≤n → m.testBit ((i-40*↑k)%533).toNat=true) :
    (chain m n).testBit (i%533).toNat=true := by
  induction n generalizing i with
  | zero => simpa [chain] using h 0 (by decide)
  | succ n ih =>
    rw [chain,Nat.testBit_and,Bool.and_eq_true]
    refine ⟨by simpa using h 0 (by omega), spinYes (by omega) (by decide) ?_⟩
    rw [show ((i%533).toNat+493)%533=((i-40)%533).toNat by omega]
    apply ih
    intro k l
    rw [show i-40-40*↑k=i-40*↑(k+1:Nat) by omega]
    exact h (k+1) (by omega)

theorem noComplement (i j : Int) :
    ¬∀ k : Nat, k<22 → bit (i-40*↑k)≠bit (j-40*↑k) := by
  intro e
  let d : Fin 533 := ⟨((j-i)%533).toNat,by omega⟩
  have a : (chain (bits ^^^ spin bits d.val) 21).testBit (i%533).toNat=true := by
    apply scan
    intro k l
    rw [Nat.testBit_xor,spinAt (m:=bits) (i:=((i-40*↑k)%533).toNat) (by decide +kernel) (by omega) d.isLt,
      show (((i-40*↑k)%533).toNat+d.val)%533=((j-40*↑k)%533).toNat by dsimp [d];omega]
    exact (show ∀ a b : Bool, a≠b → (a ^^ b)=true by decide) _ _ (e k (by omega))
  simp [complement d] at a


theorem sharp : ∀ k : Fin 21, bit (-40*225-40*↑k.val)≠bit (-40*292-40*↑k.val) := by
  decide +kernel

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Frontier.Diagonal
