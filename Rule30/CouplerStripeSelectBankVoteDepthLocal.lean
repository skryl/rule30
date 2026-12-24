import Rule30.CouplerStripeSelectBankVoteDepthScan

/-! All cells strictly west of the marker pair, including the
aligned payload, may vary. The same launch still reaches the same
address and writes the corresponding modified value. -/
namespace Rule30.WriteChain.Select.Bank.Vote.Depth
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

open Switch.Register (right Shared)
attribute [local irreducible] Switch.Register.right

variable {x y : Row} {k n : Nat} {p a : Bool}

theorem behind (k : Nat) : slot k+1≤0 := by unfold slot;omega

theorem visible (s : Shared (slot k+1) y x) : Launch y ↔ Launch x := by
  have v := behind k
  rw [spelling,spelling]
  unfold Select.Match
  have e (i : Nat) : y (3+↑i)=x (3+↑i) := s _ (by omega)
  simp only [e]

theorem sameGap (g : Gap x k a) (s : Shared (slot k+1) y x) : Gap y k a := by
  have e : slot k+1≤spot k a := by
    have := nearSpot k a
    unfold slot
    omega
  refine ⟨g.size,(s _ e).trans g.mark,?_,?_⟩
  · intro i l u
    exact (s i (by omega)).trans (g.clear i l u)
  intro m
  rw [s 1 (by have := behind k;omega),other,s _ (by unfold slot;omega)]
  exact g.short m

theorem nearby (g : Gap (epoch p n) k a) (s : Shared (slot k+1) y (epoch p n)) :
    Scan y (bit p n) k a := by
  have v := behind k
  have h : Loaded y true (bit p n) true true := by
    intro i
    exact (s _ (by omega)).trans (ready p n i)
  have u := pins p n
  refine assemble ((visible s).mpr (scan g).start)
    (Vote.round ⟨true,h,Or.inl rfl⟩) ?_ (sameGap g s)
  exact ⟨(s _ v).trans u.zero,(s _ (by omega)).trans u.one,(s _ (by omega)).trans u.two,
    (s _ (by omega)).trans u.three,(s _ (by omega)).trans u.four⟩

end Rule30.WriteChain.Select.Bank.Vote.Depth
