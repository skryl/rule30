import Rule30.PentaTollEastStrikeGridFifoDual

/-! A pair of live samples seen simultaneously at sites 7 and 3,
one-slot readback of any binary logic function, and a late listener.
The second sample time is selected by the first value on this orbit. -/
namespace Rule30.Penta.Toll.East.StrikeGrid.Fifo.Dual
set_option Elab.async false
set_option maxHeartbeats 2000000
set_option maxRecDepth 650

theorem stored (q a b c : Bool) :
    let v := if q then some a else none
    Block.packet v (second v b c)=
      if q then Block.packet (some a) (some (if a then c else b)) else 0 := by
  cases q <;> rfl

theorem bits (a b : Bool) {x y : Row}
    (h : Two.Feedback.Five.Held x y (Block.packet (some a) (some b))) :
    Block.occupied x=true ∧ x 7=a ∧ x 3=b := by
  obtain ⟨u,v,z⟩ := Block.observe a (some b) h
  exact ⟨u,v.trans (Bool.true_and _),z _ rfl⟩

theorem layout (p w : List Bool) (g : Policy) (x : Row) (j : Nat) :
    Block.packet (opened p w g x j) (result p w g x j)=
      if live p w g x j then Block.packet (some (first p w g x j)) (some (reply p w g x j)) else 0 := by
  exact stored (live p w g x j) (first p w g x j) (low p w x j) (high p w x j)

theorem snapshot (p w : List Bool) (g : Policy) (u : List Bool) (j : Nat) :
    let x := (install p w g).row u
    let y := run x (524288*(start p w j+(w.length+3)))
    Block.occupied y=live p w g x j ∧
      (live p w g x j=true → y 7=first p w g x j ∧ y 3=reply p w g x j) := by
  dsimp only
  let x := (install p w g).row u
  have h := runs (seed p w g u) (start p w j+(w.length+3))
  rw [(current p g _ j (show w.length+3<span w by rw [width];omega)).1,frame,
    if_neg (by omega),if_neg (by omega),if_pos rfl,layout] at h
  cases e : live p w g ((install p w g).row u) j
  · rw [e,if_neg (by decide)] at h
    exact ⟨(Block.observe false none h).1,by simp⟩
  rw [e,if_pos rfl] at h
  have a := bits (first p w g x j) (reply p w g x j) h
  exact ⟨a.1,fun _ => a.2⟩

theorem gate (p w : List Bool) (g : Policy) (u : List Bool) (j : Nat) :
    let x := (install p w g).row u
    let y := run x (524288*(start p w j+(w.length+4)))
    y 5=live p w g x j ∧ y 7=live p w g x (j+1) := by
  dsimp only
  have h := runs (seed p w g u) (start p w j+(w.length+4))
  rw [(current p g _ j (show w.length+4<span w by rw [width];omega)).1,frame,
    if_neg (by omega),if_neg (by omega),if_neg (by omega)] at h
  have a : ∀v,let z := Two.Feedback.Five.packet (Block.packet none v)
      z.testBit 5=(!v.isNone) ∧ z.testBit 7=v.getD false := by
    rintro (_|(_|_)) <;> exact ⟨rfl,rfl⟩
  refine ⟨(Stem.sample h 5 (by decide)).trans ?_,(Stem.sample h 7 (by decide)).trans ?_⟩
  · rw [(a _).1,(valid _ _ _ _ _).2.2.1,Bool.not_not]
  rw [(a _).2,(valid _ _ _ _ _).2.2.2]

theorem register (p w : List Bool) (g : Policy) (u : List Bool) (j i : Nat) (l : i<w.length) :
    let x := (install p w g).row u
    let y := run x (524288*(start p w j+(i+1)))
    Block.occupied y=live p w g x j ∧ y 7=(live p w g x j && w[i]) ∧
      (live p w g x j=true → y 3=first p w g x j) := by
  dsimp only
  have d := runs (seed p w g u) (start p w j+(i+1))
  rw [(current p g _ j (show i+1<span w by rw [width];omega)).1,frame,if_pos (by omega),
    List.getElem?_eq_getElem l] at d
  obtain ⟨a,b,c⟩ := Block.observe _ _ d
  have eq : ∀x,(opened p w g x j).isSome=live p w g x j := by
    intro x
    rw [opened,Block.select]
    cases live p w g x j <;> rfl
  rw [eq] at a b
  exact ⟨a,b,fun h => c _ (by rw [opened,Block.select,h];rfl)⟩

theorem literal (p w : List Bool) (f : Logic) (x : Row) (j : Nat) :
    first p w (Admission.allow,f) x j=pickup x (start p w j) := by
  rw [first]
  cases pickup x (start p w j) <;> rfl

/-- Live pair followed by a binary truth-table operation.
For j=0 the only enable condition is a high in the original input. -/
theorem twoLive (p w : List Bool) (f : Logic) (u : List Bool) (j : Nat) :
    let g : Policy := (Admission.allow,f)
    let x := (install p w g).row u
    let k := start p w j
    let a := run x (524288*k+69108) 168
    let b := run x (524288*(k+w.length+1+a.toNat)+69108) 168
    let y := run x (524288*(k+(w.length+3)))
    let z := run x (524288*(k+(w.length+4)))
    live p w g x j=true →
      Block.occupied y=true ∧ y 7=a ∧ y 3=b ∧ z 5=true ∧ z 7=accept f a b := by
  dsimp only
  intro h
  have a := snapshot p w (Admission.allow,f) u j
  have z := gate p w (Admission.allow,f) u j
  dsimp only at a z
  obtain ⟨e,v⟩ := a.2 h
  rw [chosen,literal] at v
  rw [literal] at e
  rw [h,live,h,Bool.true_and,answer,chosen,literal] at z
  exact ⟨a.1.trans h,e,v,z⟩

theorem persists (p w : List Bool) (g : Policy) (x : Row) (k d : Nat)
    (e : event p w g x k=true) : event p w g x (k+d)=true := by
  rw [drained] at e ⊢
  obtain ⟨l,h|⟨j,b,c⟩⟩ := e
  · exact ⟨by omega,Or.inl h⟩
  exact ⟨by omega,Or.inr ⟨j,by omega,c⟩⟩

theorem listener (p w : List Bool) (g : Policy) (u : List Bool) (t : Nat) :
    let x := (install p w g).row u
    (∃v,t≤v ∧ Plate.alarm.fires (run x v)) ↔
      p.any id=false ∨ ∃j,answer p w g x j=false := by
  dsimp only
  constructor
  · rintro ⟨v,_,e⟩
    obtain ⟨k,_,z⟩ := (exactTimes p w g u v).mp e
    obtain ⟨_,a|⟨j,_,b⟩⟩ := (drained _ _ _ _ _).mp z
    · exact Or.inl a
    exact Or.inr ⟨j,b⟩
  rintro (a|⟨j,b⟩)
  · exact ⟨524288*(p.length+t)+69537,by omega,(strict p w g u _).mpr
      ⟨_,rfl,by omega,Or.inl a⟩⟩
  have l : p.length≤start p w (j+1) := by unfold start Block.start;omega
  exact ⟨524288*(start p w (j+1)+t)+69537,by omega,(strict p w g u _).mpr
    ⟨_,rfl,by omega,Or.inr ⟨j,by omega,b⟩⟩⟩

end Rule30.Penta.Toll.East.StrikeGrid.Fifo.Dual
