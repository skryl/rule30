import Rule30.BlankCodeDouble

/-!
Exact classification for the single seed without a common grid.
Width one is excluded because a singleton tile can record any row.
-/
namespace Rule30.BlankCode

variable {m n t : Nat} {w x y : Row} {b d : Int}

variable {s : Row} {c i : Int} {h u v : Nat}
open Center
open Center.Reverse (word short)

variable {S : Int → Prop} {r l : Int}

set_option maxHeartbeats 6000000 in
theorem Copies.early (age : t<17) (p : 2≤m) (q : Copies m (run Counter.one t) (0-↑t) S)
    (l : m≤2*t) : m=2 ∧ (t=3 ∨ t=7) := by
  have check : ∀u : Fin 17, ∀r : Fin 33, 2≤r.val → r.val≤2*u.val →
      BlankCode.greedy (Counter.read u.val) r.val 65 33 0=true →
      r.val=2 ∧ (u.val=3 ∨ u.val=7) := by decide +kernel
  have e := q.greedy (n:=65) (f:=Counter.read t) (by omega) (Center.single.after _)
    (fun j _ => read_one t j) 33 0 (by rw [Int.natCast_zero];exact q.start q.first)
  exact check ⟨t,age⟩ ⟨m,by omega⟩ p l e

/-- The only sub-full-width possibilities at any time are disjoint
pairs of highs at ticks three and seven. -/
theorem Copies.classify (t : Nat) (wide : 2≤m) :
    (∃S, Copies m (run Counter.one t) (0-↑t) S) ↔
      2*t+1≤m ∨ (m=2 ∧ (t=3 ∨ t=7)) := by
  have f : Whole Counter.one 0 0 :=
    ⟨Center.single,by decide,fun i l => decide_eq_false (by omega)⟩
  constructor
  · rintro ⟨S,q⟩
    by_cases l : 2*t+1≤m
    · exact Or.inl l
    by_cases age : 17≤t
    · have e := (Copies.exact f age (by omega) wide).mp ⟨S,q⟩
      omega
    exact Or.inr (q.early (by omega) wide (by omega))
  rintro (l|⟨rfl,rfl|rfl⟩)
  · exact ⟨_,Copies.fit (f.after t) (by omega)⟩
  · exact ⟨_,thirdPairs⟩
  · exact ⟨_,seventhPairs⟩

end Rule30.BlankCode
