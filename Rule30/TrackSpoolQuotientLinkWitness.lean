import Rule30.TrackSpoolQuotientLinkCause

/-! Every completed second pair in a successful run admits the intervention. -/
namespace Rule30.TrackSpool.Quotient.Link

private theorem hit_of_out (q : R) (c : Cell) (r : right q=true) (h : c.out q=true) :
    c=hit ∧ c.hit q=true := by
  have g : ∀k x q,right q=true → (Cell.mk k x).out q=true →
      Cell.mk k x=hit ∧ (Cell.mk k x).hit q=true := by
    intro k;cases k <;> decide +kernel
  cases c
  exact g _ _ _ r h

private theorem locate (q : R) (v : List Cell) (i : Nat) (r : right q=true)
    (h : (axis true q v)[i]?=some true) :
    ∃y z, v=y++hit::z ∧ y.length=i ∧ (axis false q v)[i]?=some true := by
  induction v generalizing q i with
  | nil => simp [axis] at h
  | cons c v ih =>
    cases i with
    | zero =>
      rw [axis,List.getElem?_cons_zero,Option.some.injEq] at h
      obtain ⟨a,b⟩ := hit_of_out q c r h
      exact ⟨[],v,by rw [a];rfl,rfl,congrArg some b⟩
    | succ i =>
      have g : right (c.move q)=true := (preserved q [c]).trans r
      rw [axis,List.getElem?_cons_succ] at h
      obtain ⟨y,z,d,m,k⟩ := ih _ i g h
      exact ⟨c::y,z,by rw [d];rfl,by rw [List.length_cons,m],k⟩

theorem participant (w : Tape) (i : Nat) (r : w.count true%4=0)
    (h : (mask true (board w) w.length)[i]?=some true) :
    ∃y z,Present w y z ∧ y.length=i := by
  rw [physical] at h
  have e : right (enter w)=true := by rw [(normal w).mpr r];rfl
  obtain ⟨y,z,d,g,k⟩ := locate _ _ _ e h
  exact ⟨y,z,⟨d,by rw [g,physical];exact k⟩,g⟩

theorem positions (w : Tape) (r : w.count true%4=0) :
    (mask true (board w) w.length).count true=w.count true/4 := by
  obtain ⟨_,_,a,_⟩ := two w
  rw [a,division,division,if_pos (by omega : w.count true%2=0),if_pos (by omega)]
  omega

theorem eligible (w : Tape) : (∃y z,Present w y z) ↔ 0<w.count true ∧ w.count true%4=0 := by
  constructor
  · rintro ⟨y,z,h⟩
    have e := h.2
    have p : 0<(mask false (board w) w.length).count true :=
      List.count_pos_iff.mpr (List.mem_iff_getElem?.mpr ⟨_,e⟩)
    have r := (normal w).mp h.active.2.1
    rw [(two w).1,division] at p
    exact ⟨by split at p <;> omega,r⟩
  rintro ⟨l,r⟩
  have p : 0<(mask true (board w) w.length).count true := by rw [positions w r];omega
  obtain ⟨i,e⟩ := List.mem_iff_getElem?.mp (List.count_pos_iff.mp p)
  obtain ⟨y,z,h,_⟩ := participant w i r e
  exact ⟨y,z,h⟩

end Rule30.TrackSpool.Quotient.Link
