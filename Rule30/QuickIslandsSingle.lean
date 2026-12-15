import Rule30.QuickIslandsPersistence

/-! In the separated encoding a change at just one source bit
affects one fixed patch. For equal lengths the whole patch in
turn depends on just that bit. -/
namespace Rule30.Quick.Islands.Tag

variable {w v : Tape} {i : Nat}

theorem own (l : w.length=v.length) (a : i<w.length) (h : bit w i=bit v i) :
    load w (location w i)=load v (location w i) := by
  have b : i<v.length := by omega
  unfold location
  split
  · rw [one a,one b,pass1,pass1,h]
  split
  · rw [three a,show thirdSlot w i=thirdSlot v i by simp [thirdSlot,l],three b,
      pass3,pass3,h]
  rw [two a,show secondSlot w i=secondSlot v i by simp [secondSlot,l],two b,
    pass2,pass2,h,l]

theorem other (l : w.length=v.length) (a : i<w.length)
    (h : ∀ j<w.length,j≠i → bit w j=bit v j) (k : Nat) (e : k≠location w i) :
    load w k=load v k := by
  unfold location firstSlot secondSlot thirdSlot at e
  by_cases z : k=0
  · rw [z,front,front]
  by_cases b : k<w.length+1
  · obtain ⟨j,m,rfl⟩ : ∃ j,j<w.length ∧ k=firstSlot j :=
      ⟨k-1,by omega,by unfold firstSlot;omega⟩
    rw [one m,one (by omega : j<v.length),pass1,pass1]
    split
    · rw [h _ m (by rintro rfl;simp_all [firstSlot])]
    rfl
  by_cases c : k=w.length+1
  · rw [c,separate,l,separate]
  by_cases d : k<2*w.length+2
  · obtain ⟨j,m,rfl⟩ : ∃ j,j<w.length ∧ k=secondSlot w j :=
      ⟨k-(w.length+2),by omega,by unfold secondSlot;omega⟩
    rw [two m,show secondSlot w j=secondSlot v j by simp [secondSlot,l],
      two (by omega : j<v.length)]
    by_cases p : j=i
    · subst j
      by_cases t : i%4=2 ∨ i%4=3
      · simp [pass2,show i%4≠0 by omega,show i%4≠1 by omega]
      simp [secondSlot,show i%4≠2 by omega,show i%4≠3 by omega] at e
    simp only [pass2,h j m p,l]
  by_cases g : k<3*w.length+2
  · obtain ⟨j,m,rfl⟩ : ∃ j,j<w.length ∧ k=thirdSlot w j :=
      ⟨k-(2*w.length+2),by omega,by unfold thirdSlot;omega⟩
    rw [three m,show thirdSlot w j=thirdSlot v j by simp [thirdSlot,l],
      three (by omega : j<v.length),pass3,pass3]
    split
    · rw [h _ m (by rintro rfl;simp_all [thirdSlot])]
    rfl
  by_cases r : k=last w
  · rw [r,finish,show last w=last v by simp [last,l],finish]
  unfold last at r
  rw [beyond (by unfold last;omega : last w<k),beyond (by unfold last;omega : last v<k)]

theorem isolated (l : w.length=v.length) (a : i<w.length) (k : Nat) :
    (Piece (location w i) k → bit w i=bit v i →
        board (load w) (-↑k)=board (load v) (-↑k)) ∧
    (¬Piece (location w i) k → (∀ j<w.length,j≠i → bit w j=bit v j) →
        board (load w) (-↑k)=board (load v) (-↑k)) := by
  rw [board,board,row,row,Decade.west,Decade.west]
  exact ⟨fun p h => independent _ _ _ k p (own l a h),
         fun p h => outside _ _ _ k (other l a h) p⟩

end Rule30.Quick.Islands.Tag
