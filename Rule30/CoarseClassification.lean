import Rule30.CoarseCheck

/-!
The 16 rigid elementary rules and the 240 with explicit positive
certificates exhaust all 256 Wolfram numbers. No bound on the
negative cases is imposed in either theorem.
-/
namespace Rule30.Coarse

theorem classification {n : Nat} (e : n<256) :
    (n∈sixteen ∧ Rigid (wolfram n)) ∨ (n∉sixteen ∧ Binary (wolfram n)) := by
  by_cases h : n∈sixteen
  · exact Or.inl ⟨h,all_sixteen h⟩
  exact Or.inr ⟨h,alternative e h⟩

theorem rigid_iff {n : Nat} (e : n<256) : Rigid (wolfram n) ↔ n∈sixteen := by
  refine ⟨fun h => ?_,all_sixteen⟩
  rcases classification e with ⟨a,_⟩|⟨_,b⟩
  · exact a
  exact False.elim (h.no_binary b)

theorem binary_iff {n : Nat} (e : n<256) : Binary (wolfram n) ↔ n∉sixteen :=
  ⟨fun b h => (all_sixteen h).no_binary b,alternative e⟩

/-- Size nine suffices whenever any width works. -/
theorem complete {n : Nat} (e : n<256) :
    Reducible (wolfram n) ↔ Binary (wolfram n) :=
  ⟨fun h => (binary_iff e).mpr (fun a => (all_sixteen a).no_reduction h),Binary.reducible⟩

theorem answer {n : Nat} (e : n<256) :
    Reducible (wolfram n) ↔ n∉sixteen := (complete e).trans (binary_iff e)

end Rule30.Coarse
