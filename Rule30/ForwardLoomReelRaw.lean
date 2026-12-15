import Rule30.ForwardLoomReelCode

/-! For two equal-length inputs, every differing cell of the
installed rows is the literal payload of a differing letter. -/
namespace Rule30.ForwardLoom.Reel

variable {w v : Word} (h : w.length=v.length)

include h

theorem flags (i : Int) : (tape w i).flag=(tape v i).flag := by
  unfold tape item
  split
  · rfl
  split
  · rw [dif_pos (by omega)];rfl
  rw [dif_neg (by omega),h]

theorem contents (i : Int) : (tape w i).payload≠(tape v i).payload ↔
    ∃n : Nat,i=↑n ∧ w[n]?≠v[n]? := by
  by_cases e : i<0
  · rw [blank _ _ (.inl e),blank _ _ (.inl e)]
    exact iff_of_false (fun g => g rfl) (by rintro ⟨n,q,_⟩;omega)
  let k := i.toNat
  have q : i=↑k := by unfold k;omega
  rw [q,listItem,listItem]
  simp only [Int.ofNat_inj,exists_eq_left']
  rw [item,item]
  split
  · rename_i l
    rw [dif_pos (by omega),List.getElem?_eq_getElem l,List.getElem?_eq_getElem (by omega)]
    simp [Record.payload]
  rw [dif_neg (by omega),h,List.getElem?_eq_none (by omega),List.getElem?_eq_none (by omega)]
  simp

theorem raw (i : Int) : code.row w i≠code.row v i ↔
    ∃n : Nat,i=port (-↑n) ∧ w[n]?≠v[n]? := by
  rw [encoded,encoded,install,install,fixed]
  constructor
  · rintro ⟨u,d⟩
    unfold plain tracks at d
    split at d
    · contradiction
    split at d
    · contradiction
    split at d
    · obtain ⟨n,r,l⟩ := (contents h _).mp d
      exact ⟨n,by unfold port;omega,l⟩
    split at d
    · exact False.elim (d (flags h _))
    contradiction
  rintro ⟨n,rfl,d⟩
  refine ⟨by unfold port;omega,?_⟩
  rw [show port (-↑n)/26= -17*↑n by unfold port;omega,
    (plainHas _).2.1,(plainHas _).2.1,contents h]
  exact ⟨_,rfl,d⟩

end Rule30.ForwardLoom.Reel
