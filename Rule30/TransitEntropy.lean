import Rule30.TransitReplace
import Rule30.TransitExactCost

/-!
A missing transition forces a double exponential gap in the
number of different physical actions, even when actions from
all finite exteriors are pooled. Enough distinct actions in the
pool suffice for every action on one orbit at each width.
-/
namespace Rule30.Transit.Experiments
open Arithmetic
open Controlled.Exact.Codes (countBits indexWord index_unique)
open Capacity.PairBound (joint apart)

def Seen (n S : Nat) : Prop :=
  ∃ w : Nat → Word, (∀ i, PhysicalWord (w i)) ∧
    ∀ i j, i < S → j < S → Equivalent n (w i) (w j) → i=j

private theorem upper_index {u A S : Nat} (p : u < S*A) : u/A < S := by
  apply Nat.lt_of_not_ge
  intro no
  have r := Nat.mul_le_mul_left A no
  have q := Nat.mod_add_div u A
  rw [Nat.mul_comm S] at p
  omega

theorem gap {m d S : Nat} {x y : X} (h : Block m x y) (s : Seen (width m d) S) :
    S * 2^(m*2^d) ≤ 2^(countBits (width m d)) * (2^m-1)^(2^d) := by
  obtain ⟨w,u,distinct⟩ := s
  let A := 2^(m*2^d)
  let B := (2^m-1)^(2^d)
  let C := 2^(countBits (width m d))
  let word (i : Nat) := w (i/A)
  let j (i : Nat) := Classical.choose (code m d x (word i) (i%A))
  have spec (i : Nat) : j i < C ∧ ∀ z, Agree (width m d)
      (scan (indexWord (width m d) (j i)) z) (replace m d x (word i) (i%A) z) :=
    Classical.choose_spec (code m d x (word i) (i%A))
  let old (i : Nat) := store m d x y (word i)
  have old_lt (i : Nat) : old i < B := store_lt h (u _)
  let r (i : Nat) := j i*B+old i
  have bound (i : Nat) : r i < C*B := joint (spec i).1 (old_lt i)
  obtain ⟨a,b,lt,le,eq⟩ := Cascade.duplicate _ r bound
  apply Nat.le_of_not_gt
  intro bad
  have l : b < S*A := Nat.lt_of_le_of_lt le bad
  obtain ⟨id,save⟩ := apart (old_lt a) (old_lt b) eq
  have common (z : Tape) : Agree (width m d)
      (replace m d x (word a) (a%A) z) (replace m d x (word b) (b%A) z) := by
    intro i hi
    have p := (spec a).2 z i hi
    rw [id] at p
    exact p.symm.trans ((spec b).2 z i hi)
  have hl (i : Nat) : i%A < 2^(m*2^d) := Nat.mod_lt _ (Nat.pow_pos (by decide))
  obtain ⟨rem,action⟩ := undo h (u _) (u _) (hl a) (hl b) common save
  have div := distinct _ _ (upper_index (Nat.lt_trans lt l)) (upper_index l) action
  have sum := Nat.mod_add_div a A
  rw [div,rem,Nat.mod_add_div] at sum
  omega

theorem failure_entropy (bad : ¬ Physical) :
    ∃ m, 0 < m ∧ ∀ d S, Seen (width m d) S →
      S * 2^(m*2^d) ≤ 2^(countBits (width m d)) * (2^m-1)^(2^d) := by
  obtain ⟨m,x,y,_,p,h⟩ := Capacity.blocked_of_failure bad
  exact ⟨m,p,fun _ _ s => gap h.1 s⟩

/-- The count is taken over any collection of input exteriors at
arbitrary times. A common source and any closure under composition
are unnecessary in this hypothesis. -/
def Abundant : Prop :=
  ∀ m, 0 < m → ∃ d S, Seen (width m d) S ∧
    2^(countBits (width m d)) * (2^m-1)^(2^d) < S * 2^(m*2^d)

theorem complete (p : Physical) (n : Nat) : Seen n (2^(countBits n)) := by
  obtain ⟨x,h⟩ := physical_iff_coverage.mp p n
  let t (i : Nat) := Classical.choose (h (indexWord n i))
  have act (i : Nat) : Equivalent n (path x (t i)) (indexWord n i) :=
    Classical.choose_spec (h (indexWord n i))
  refine ⟨fun i => path x (t i),fun _ => ⟨_,_,rfl⟩,fun i j a b e => ?_⟩
  exact index_unique a b ((act i).symm.trans (e.trans (act j)))

theorem abundant_iff : Abundant ↔ Physical := by
  constructor
  · intro h
    apply Classical.byContradiction
    intro bad
    obtain ⟨m,p,g⟩ := failure_entropy bad
    obtain ⟨d,S,s,r⟩ := h m p
    exact Nat.not_lt_of_le (g d S s) r
  · intro p m _
    refine ⟨0,_,complete p _,?_⟩
    rw [Nat.pow_zero,Nat.pow_one,Nat.mul_one]
    exact Nat.mul_lt_mul_of_pos_left (by have := Nat.pow_pos (n:=m) (a:=2) (by decide);omega)
      (Nat.pow_pos (by decide))

end Rule30.Transit.Experiments
