import Rule30.QuickIslandsRingParity

/-! A test associated with each input position. The parity of
source output lengths determines what site seven stores when
the inspection begins. -/
namespace Rule30.Quick.Islands.Ring.Tag

variable {x : Row} {w : Tape} {i : Nat}

theorem front (h : armed (body w) (parity w 0) x) (l : i<w.length) :
    ∃ r : Script,armed (group w i++r) (parity w i) (run x (720*i)) := by
  obtain ⟨r,p⟩ := group_at l
  rw [p] at h
  have a := carry (p:=batch w i) h
  rw [current _ _ (by omega),batch_length,show 240*(3*i)=720*i by omega] at a
  exact ⟨r,a⟩

theorem examining (h : armed (body w) (parity w 0) x) (l : i<w.length) :
    let y := run x (720*i)
    y 7=parity w i ∧ y 9=parity w i ∧
    run y 60 7=operand w i ∧ run y 240 7=operand w i ∧
    run y 240 9=operand w i ∧ run y (240+11) 0=(!active w i) := by
  obtain ⟨r,g⟩ := front h l
  simp only [group,List.cons_append,List.nil_append] at g
  obtain ⟨a,b,c⟩ := execute g
  rw [toggle_next] at a
  have j := arrival a
  rw [←run_add] at j
  exact ⟨State.read g |>.1,State.read g |>.2,c,State.read a |>.1,State.read a |>.2,j⟩

theorem interval (h : armed (body w) (parity w 0) x) (l : i<w.length)
    (r : Nat) (k : r<720) :
    watch.fires (run x (720*i+r)) ↔ Later w i ∧ r=317 := by
  obtain ⟨p,g⟩ := front h l
  simp only [group,List.cons_append,List.nil_append] at g
  rw [run_add,Ring.exact g,event]
  by_cases a : r<240
  · rw [if_pos a,toggle_report]
    simp [show r≠317 by omega]
  rw [if_neg a,event,toggle_next]
  by_cases b : r-240<240
  · rw [if_pos b,inspect_report,Bool.and_eq_true,show r-240=77 ↔ r=317 by omega,
      ←branch l]
    rfl
  rw [if_neg b,event,if_pos (by omega),toggle_report]
  simp [show r≠317 by omega]

theorem terminal_state (h : armed (body w) (parity w 0) x) :
    State terminal (parity w w.length) (run x (720*w.length)) := by
  have g := stored h
  rw [body,current _ _ (by omega),batch_length,
    show 240*(3*w.length)=720*w.length by omega] at g
  exact g

theorem events (h : armed (body w) (parity w 0) x) (t : Nat) :
    watch.fires (run x t) ↔
      (∃ i,Later w i ∧ t=720*i+317) ∨
      (∃ r,Steady w ∧ signal r ∧ t=720*w.length+r) := by
  constructor
  · intro a
    by_cases b : t<720*w.length
    · have q := interval h (by omega : t/720<w.length) (t%720) (by omega)
      rw [Nat.div_add_mod] at q
      exact .inl ⟨_,(q.mp a).1,by have := (q.mp a).2;omega⟩
    rw [show t=720*w.length+(t-720*w.length) by omega,run_add,blink (terminal_state h),
      finish] at a
    exact .inr ⟨_,a.1,a.2,by omega⟩
  rintro (⟨j,g,rfl⟩|⟨r,g,m,rfl⟩)
  · exact (interval h g.1 _ (by decide)).mpr ⟨g,rfl⟩
  rw [run_add,blink (terminal_state h),finish]
  exact ⟨g,m⟩

end Rule30.Quick.Islands.Ring.Tag
