import Rule30.QuickIslandsGroveRegister

/-! Every enabled inspection comes from one test letter.
This includes unsuccessful trials. -/
namespace Rule30.Quick.Islands.Grove

private theorem second {u : Tape} {k : Nat} (g : ∀ j,¬Tag.Direct u j)
    (h : (Tag.load u k).second=true) :
    ∃ j<u.length,j%4=1 ∧ Tag.bit u j=true ∧ k=Tag.secondSlot u j := by
  by_cases z : k=0
  · rw [z,Tag.front] at h;contradiction
  by_cases a : k<u.length+1
  · have e : k=Tag.firstSlot (k-1) := by unfold Tag.firstSlot;omega
    rw [e,Tag.one (by omega),Tag.pass1] at h
    split at h
    · exact False.elim (g _ ⟨by omega,by assumption,h⟩)
    contradiction
  by_cases b : k=u.length+1
  · rw [b,Tag.separate] at h;contradiction
  by_cases c : k<2*u.length+2
  · have e : k=Tag.secondSlot u (k-(u.length+2)) := by unfold Tag.secondSlot;omega
    rw [e,Tag.two (by omega),Tag.pass2] at h
    split at h
    · contradiction
    split at h
    · split at h
      · exact ⟨_,by omega,by assumption,h,e⟩
      contradiction
    contradiction
  rw [Tag.load,if_neg z,if_neg a,if_neg b,if_neg c] at h
  unfold Tag.pass3 at h
  repeat' split at h
  all_goals contradiction

private theorem eligible {d i : Nat} {w : Data} (h : cell (record d w) i=.test) :
    i<w.length ∧ cell w i=.test := by
  by_cases l : i<w.length
  · rw [(preserve d w i l).2.1] at h
    exact ⟨l,h⟩
  unfold cell record at h
  rw [List.getElem?_append_right (by omega)] at h
  cases e : (suffix d w.length)[i-w.length]? with
  | none => rw [e] at h;contradiction
  | some a =>
    rw [e] at h
    change a=.test at h
    have m := List.mem_of_getElem? e
    have n : Letter.test∉suffix d w.length := by simp [suffix,List.mem_replicate]
    exact False.elim (n (h ▸ m))

private theorem seated {D : Layout} {u : Tape} {k : Nat} (h : (D.plan u k).second=true) :
    ∃ i,(Tag.load u i).second=true ∧ k=D.seat i := by
  cases D
  · exact ⟨k,h,rfl⟩
  by_cases a : slot (cursor k)=k
  · rw [Tag.Layout.plan,←a,live] at h
    exact ⟨_,h,a.symm⟩
  simp [Tag.Layout.plan,spread,a,blank] at h

theorem enabled (D : Layout) (d : Nat) (w : Data) (k : Nat) :
    (D.plan (coded d w) k).second=true ↔
      ∃ i<w.length,cell w i=.test ∧ k=test D d w i := by
  constructor
  · intro h
    obtain ⟨m,q,t⟩ := seated h
    obtain ⟨j,l,p,b,rfl⟩ := second (no_direct (record d w)) q
    rw [length] at l
    have g := (bits (record d w) (j/4) (by omega)).2.1
    rw [show 4*(j/4)+1=j by omega,b] at g
    obtain ⟨a,c⟩ := eligible (of_decide_eq_true g.symm)
    exact ⟨_,a,c,by rw [test,trial,show 4*(j/4)+1=j by omega];exact t⟩
  rintro ⟨i,l,b,rfl⟩
  rw [(lines D d l).2,b];rfl

theorem date_test (D : Layout) (d : Nat) (w : Data) (i : Nat) :
    fire D d w i=240*test D d w i+77 := by cases D <;> rfl

theorem ordering (D : Layout) (d : Nat) (w : Data) (i j : Nat) :
    write D d w i<test D d w j ↔ i≤j := by
  have m : ∀ a b,a<b → D.seat a<D.seat b := by
    intro a b e
    cases D
    · exact e
    exact Nat.lt_of_lt_of_le (greater a) (grows _ _ (by omega))
  constructor
  · intro h
    by_cases l : i≤j
    · exact l
    have := m (trial d w j) (send d w i) (by unfold trial send Tag.secondSlot;omega)
    unfold write test at h
    omega
  intro l
  exact m _ _ (by unfold trial send Tag.secondSlot;omega)

theorem reports (D : Layout) (d : Nat) (w : Data) (i : Nat) :
    let p := D.plan (coded d w)
    let k := test D d w i
    (p k).report (reg p false k)=true ↔ hit w i := by
  have z := at_slot (Islands.placed (D.plan (coded d w)) false) (test D d w i)
  rw [←D.same_row] at z
  have b := (tick z).2.1 77 (by decide)
  rw [←run_add,←date_test,exact_trial,eq_self_iff_true,and_true] at b
  exact b.symm

end Rule30.Quick.Islands.Grove
