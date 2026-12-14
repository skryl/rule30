import Rule30.TransitMasks
import Rule30.TransitExactClock

/-!
A complete enumeration with exactly one binary code per distinct
action. The first bits encode the time residue. The rest encode
independent masks on the individual output cells.
-/
namespace Rule30.Controlled.Exact.Codes
open Arithmetic StripBits
open Transit (Word Equivalent)
open Transit.Clock (bits modulus equal_residue fits bound)

def countBits (m : Nat) := bits m + offset m

def delay (n : Nat) : Word := List.replicate n (false,false)

theorem delay_signature (m n : Nat) : Signature m n (scan (delay n)) := by
  have l : (delay n).length = n := by simp [delay]
  have z := recorded m (delay n)
  rwa [l] at z

def baseWord (m : Nat) (a : Tape) := delay (number a (bits m))
def desired (m : Nat) (a : Tape) := mask (scan (baseWord m a)) (shift (bits m) a)

def built (m : Nat) (a : Tape) : Partial m (number a (bits m)) m (desired m a) :=
  realize _ _ _ (mask_tri (packet _) _) (mask_signature (delay_signature _ _) _)

def word (m : Nat) (a : Tape) := (built m a).word

theorem word_value (m : Nat) (a x : Tape) (i : Nat) (hi : i < m) :
    scan (word m a) x i = desired m a x i := (built m a).correct x i hi

theorem word_clock (m : Nat) (a : Tape) :
    (word m a).length % modulus m = number a (bits m) := by
  have q := Transit.Synchrony.restrict_mod (built m a).time (bound m)
  rwa [Nat.mod_eq_of_lt (small a (bits m))] at q

theorem same {m : Nat} {a b : Tape} :
    Equivalent m (word m a) (word m b) ↔ Agree (countBits m) a b := by
  rw [countBits,split,← numeric]
  constructor
  · intro e
    have q := equal_residue e
    rw [word_clock,word_clock] at q
    refine ⟨q,(mask_same (scan (baseWord m b))).mp ?_⟩
    intro x i lt
    have z := e x i lt
    rw [word_value _ _ _ _ lt,word_value _ _ _ _ lt] at z
    unfold desired baseWord at z
    rwa [q] at z
  rintro ⟨q,d⟩ x i lt
  rw [word_value _ _ _ _ lt,word_value _ _ _ _ lt]
  unfold desired baseWord
  rw [q]
  exact (mask_same _).mpr d x i lt

theorem all_words (m : Nat) (w : Word) : ∃ a, Equivalent m (word m a) w := by
  let L := w.length % modulus m
  have p : Signature m L (scan w) :=
    (recorded m w).retime (fits m) (Nat.mod_mod _ _).symm
  obtain ⟨c,d⟩ := mask_all (packet _) (packet _) (delay_signature m L) p
  let a := join (bits m) L.testBit c
  have q : number a (bits m) = L := (numeric.mpr (head _ _ _)).trans
    (representative (Nat.mod_lt _ (Nat.pow_pos (by decide))))
  refine ⟨a,fun x i lt => ?_⟩
  rw [word_value _ _ _ _ lt]
  unfold desired baseWord
  rw [q,show shift (bits m) a = c by exact tail _ _ _]
  exact d x i lt

def indexWord (m i : Nat) := word m i.testBit

/-- Distinct code indices below 2^countBits produce distinct actions. -/
theorem index_unique {m i j : Nat} (a : i < 2^(countBits m)) (b : j < 2^(countBits m))
    (h : Equivalent m (indexWord m i) (indexWord m j)) : i=j := by
  have e := numeric.mpr (same.mp h)
  rwa [representative a,representative b] at e

/-- Every word has an index in the same range. -/
theorem index_all (m : Nat) (w : Word) :
    ∃ i, i < 2^(countBits m) ∧ Equivalent m (indexWord m i) w := by
  obtain ⟨a,e⟩ := all_words m w
  exact ⟨_,small a (countBits m),(same.mpr (label a _)).trans e⟩

theorem enumeration (m : Nat) :
    (∀ i j, i < 2^(countBits m) → j < 2^(countBits m) →
      (Equivalent m (indexWord m i) (indexWord m j) ↔ i=j)) ∧
    (∀ w, ∃ i, i < 2^(countBits m) ∧ Equivalent m (indexWord m i) w) :=
  ⟨fun _ _ a b => ⟨index_unique a b,by rintro rfl;exact Equivalent.refl _ _⟩,index_all m⟩

end Rule30.Controlled.Exact.Codes
