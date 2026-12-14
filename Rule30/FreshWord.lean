import Rule30.FreshScan

/-!
A finite state word consisting of exactly the prefix before the
untouched periodic tail. One pass may extend or shorten the word.
There is no padding to an externally prescribed length.
-/
namespace Rule30.Rotor.Fresh
open Ruler Diagonal

def extent (u v : Tape) : Nat → Nat
  | 0 => 0
  | d+1 => if u d=v d then extent u v d else d+1

def clip (u v : Tape) (d : Nat) : List Digit :=
  List.ofFn fun i : Fin (extent u v d) => u i

def decode (n : Nat) (w : List Digit) : Tape := fun i => w[i]?.getD (ref n i)

structure Exact (x : Row) (n : Nat) (w : List Digit) : Prop where
  read : pairAt x n=decode n w
  least : ∀ d, Tail (pairAt x n) (ref n) d → w.length≤d

def pass (n : Nat) (w : List Digit) :=
  clip (turn (decode n w)) (ref (n+1)) (w.length+3706)

def iterate (w : List Digit) : Nat → List Digit
  | 0 => w
  | n+1 => pass n (iterate w n)

variable {x y : Row} {u v : Tape} {n d : Nat} {w : List Digit}

theorem extent_le (u v : Tape) (d : Nat) : extent u v d≤d := by
  induction d with
  | zero => exact Nat.le_refl _
  | succ d ih => rw [extent];split <;> omega

theorem extent_min (h : Tail u v d) (k : Nat) : extent u v k≤d := by
  induction k with
  | zero => exact Nat.zero_le _
  | succ k ih =>
    rw [extent];split
    · exact ih
    next ne => exact Nat.le_of_not_lt fun lt => ne (h k (by omega))

theorem Tail.extent (h : Tail u v d) : Tail u v (Fresh.extent u v d) := by
  induction d with
  | zero => exact h
  | succ d ih =>
    rw [Fresh.extent];split
    next e =>
      apply ih
      intro i hi
      by_cases l : i=d
      · rw [l,e]
      exact h i (by omega)
    exact h

theorem encoded (n : Nat) (w : List Digit) :
    Tail (decode n w) (ref n) w.length := by
  intro i h
  simp only [decode,List.getElem?_eq_none h,Option.getD_none]

theorem Exact.tail (h : Exact x n w) : Tail (pairAt x n) (ref n) w.length := by
  rw [h.read];exact encoded _ _

theorem Exact.inside (h : Exact x n w) {i : Nat} (hi : i<w.length) :
    pairAt x n i=w[i] := by
  rw [h.read,decode,List.getElem?_eq_getElem hi];rfl

theorem exact_clip (e : Tail (pairAt x n) (ref n) d) :
    Exact x n (clip (pairAt x n) (ref n) d) := by
  constructor
  · funext i
    by_cases l : i<(clip (pairAt x n) (ref n) d).length
    · rw [decode,List.getElem?_eq_getElem l]
      simp only [clip,List.getElem_ofFn,Option.getD_some]
    rw [encoded _ _ i (by omega)]
    simp only [clip,List.length_ofFn] at l
    exact e.extent i (by omega)
  intro k h
  rw [clip,List.length_ofFn]
  exact extent_min h _

theorem Exact.last (h : Exact x n w) (i : Nat) (e : i+1=w.length) :
    pairAt x n i≠ref n i := by
  intro z
  have t : Tail (pairAt x n) (ref n) i := by
    intro k hk
    by_cases l : k=i
    · rw [l,z]
    exact h.tail k (by omega)
  have := h.least i t
  omega

theorem Exact.next (h : Exact x n w) (b : Blank x) :
    Exact x (n+1) (pass n w) := by
  have t : Tail (pairAt x (n+1)) (ref (n+1)) (w.length+3706) := by
    rw [b.advance];exact h.tail.next
  rw [pass,← h.read,← b.advance]
  exact exact_clip t

theorem Exact.all (h : Exact x 0 w) (b : Blank x) (n : Nat) : Exact x n (iterate w n) := by
  induction n with
  | zero => exact h
  | succ n ih => exact ih.next b

theorem side (x : Row) (n : Nat) (w : List Digit) (h : Exact x n w) :
    GrowingWord.readWord (frame x n) w.length=w := by
  apply List.ext_getElem
  · simp [GrowingWord.readWord]
  intro i _ hi
  change (GrowingWord.readWord (GrowingWord.front x n) _)[i]=_
  simp only [GrowingWord.readWord,List.getElem_ofFn,GrowingWord.digitAt_eq,GrowingWord.front_data]
  exact h.inside hi

def word (n : Nat) := iterate [(true,false)] n

theorem start_exact : Exact start 0 [(true,false)] := by
  have e : pairAt start 0 0=(true,false) := by decide +kernel
  have z : pairAt start 0 0≠ref 0 0 := by decide +kernel
  constructor
  · funext i
    cases i with
    | zero => exact e
    | succ i => exact (one _ (by omega)).trans ((encoded _ [(true,false)] _ (by simp)).symm)
  intro d h
  change 1≤d
  exact Nat.le_of_not_lt fun lt => z (h _ (by omega))

theorem physical (n : Nat) : Exact start n (word n) := start_exact.all blank _

theorem general (b : Blank x) (e : Stock x (-↑d)) :
    ∃ w, w.length≤3705*(d+1) ∧ ∀ n, Exact x n (iterate w n) := by
  have h := exact_clip (initial e)
  exact ⟨_,h.least _ (initial e),h.all b⟩

theorem wider (w : List Digit) (n : Nat) : (pass n w).length≤w.length+3706 := by
  rw [pass,clip,List.length_ofFn]; exact extent_le _ _ _

theorem narrower (n : Nat) {w z : List Digit}
    (h : Exact x n w) (p : Exact x (n+1) z) : w.length≤z.length+1 := by
  apply h.least
  intro i hi
  obtain ⟨k,rfl⟩ : ∃ k, i=k+1 := ⟨i-1,by omega⟩
  have a := p.tail (k+1) (by omega)
  have c := p.tail k (by omega)
  rw [ref,relay,relay] at a
  rw [c] at a
  have injective : ∀ u v q : Digit, send u q=send v q → u=v := by
    rintro ⟨a,d⟩ ⟨e,f⟩ ⟨g,h⟩;decide +revert +kernel
  exact injective _ _ _ a

end Rule30.Rotor.Fresh
