import Rule30.TrackCrossedInstall

/-! Every input difference, and only that difference, is visible at
the two one-hot positions for the corresponding letter. -/
namespace Rule30.TrackCrossed
open HiddenTile.Ivy.Fifo (Word)
set_option Elab.async false
set_option maxHeartbeats 2200000

theorem layout (v w : Word) (l : v.length=w.length) (j : Int) :
    row v j≠row w j ↔ ∃i,i<w.length ∧ v[i]?≠w[i]? ∧
      (j=location i 2 ∨ j=location i 3) := by
  constructor
  · intro g
    rw [row,row] at g
    by_cases h : j<2464
    · rw [if_pos h,if_pos h] at g
      have c (i : Nat) (t : atIndex v i≠atIndex w i) :
          i<w.length ∧ v[i]?≠w[i]? := by
        constructor
        · apply Nat.lt_of_not_ge;intro r
          exact t (by rw [atIndex,atIndex,List.getElem?_eq_none (by omega : v.length≤i),
                           List.getElem?_eq_none (by omega : w.length≤i)])
        exact fun e => t (by rw [atIndex,atIndex,e])
      by_cases a : j=790
      · rw [a,(insertion _ _).1,(insertion _ _).1] at g
        exact ⟨2,(c _ g).1,(c _ g).2,Or.inr a⟩
      by_cases b : j=1623
      · rw [b,(insertion _ _).2,(insertion _ _).2] at g
        exact ⟨6,(c _ g).1,(c _ g).2,Or.inr b⟩
      exact (g (fixed _ _ _ _ _ a b)).elim
    rw [if_neg h,if_neg h] at g
    dsimp only at g
    by_cases e : (j-2464).toNat/830=27 ∨ (j-2464).toNat/830=75
    · simp [e] at g
    rw [if_neg e,if_neg e] at g
    have g := (TrackFork.layout true 0 v w l (j-2464)).mp g
    have d : TrackBrake.pitch (0+1)=830 := rfl
    have m : 2*TrackBrake.stop (0+1)+16=790 := rfl
    rw [d,m] at g
    refine ⟨_,g.2.1,g.2.2.2.2,?_⟩
    simp only [location,shift]
    rcases g.2.2.2.1 with m|m
    · left;split <;> omega
    right;split <;> omega
  rintro ⟨i,h,e,a|a⟩
  all_goals
    have t : i<v.length := by omega
    rw [List.getElem?_eq_getElem t,List.getElem?_eq_getElem h] at e
    rw [a,input (List.getElem?_eq_getElem t) (by decide),
      input (List.getElem?_eq_getElem h) (by decide)]
    cases u : v[i] <;> cases r : w[i] <;> simp [u,r,TrackBrake.raw] at e ⊢

end Rule30.TrackCrossed
