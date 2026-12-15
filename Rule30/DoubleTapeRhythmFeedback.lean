import Rule30.DoubleTapeRhythmEdit

/-! Infinitely many consecutive decisions have a one-cell causal
link. Every low-to-high transition becomes high-to-low under a
change of the physical output or its inverse, and the two branches
continue as autonomous selectors. -/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape.Receiver.Rhythm
set_option Elab.async false

def Rise (x : Row) (a : Int) (k : Nat) := signal x a k=false ∧ signal x a (k+1)=true

def Exchange (x : Row) (a : Int) :=
  let y := branch x a
  (∃ t : Nat, (t=4 ∨ t=5) ∧
    let i := a+13-t
    let z := flip (run x t) i
    z i=(!run x t i) ∧ (∀ j≠i, z j=run x t j) ∧
    run x t i=(if t=4 then !(run x 5 (a+8)) else run x 5 (a+8)) ∧ y=run z (5-t)) ∧
  run x 5 (a+8)=false ∧ y (a+8)=true ∧
  Core (run x 11) a ∧ Core (run y 6) a ∧
  run x 16 (a+8)=true ∧ run y 11 (a+8)=false

variable {x : Row} {a : Int} {k : Nat}

theorem Core.rise (h : Core x a) (k : Nat) :
    ∃ j, k≤j ∧ j≤k+7 ∧ Rise x a j := by
  obtain ⟨i,lo,hi,off⟩ := h.pulse k false
  obtain ⟨j,lo',hi',on⟩ := h.pulse i true
  change i≤k+2 at hi
  change j≤i+6 at hi'
  apply Classical.byContradiction
  intro never
  have low (n : Nat) (hn : n≤j) (ge : i≤n) : signal x a n=false := by
    induction n with
    | zero => rwa [show 0=i by omega]
    | succ n ih =>
      by_cases eq : n+1=i
      · rwa [eq]
      exact Bool.eq_false_iff.mpr (fun v => never
        ⟨n,by omega,by omega,ih (by omega) (by omega),v⟩)
  exact Bool.false_ne_true ((low j (by omega) lo').symm.trans on)

theorem Core.exchange (h : Core x a) (off : run x 5 (a+8)=false)
    (on : run x 16 (a+8)=true) : Exchange x a := by
  obtain ⟨high,ready,zero⟩ := h.redirect (h.write.2.1.symm.trans off)
  have v := ready.write.2.1.trans zero
  rw [←run_add] at v
  refine ⟨?_,off,high,h.cycle.1,ready,on,v⟩
  by_cases b : state x a%16=8
  · refine ⟨4,.inl rfl,if_pos rfl,fun _ ne => if_neg ne,?_,?_⟩
    · rw [show a+13-↑(4:Nat)=a+9 by omega,h.write.1,h.write.2.1]
      rfl
    rw [branch,if_pos b,show a+13-↑(4:Nat)=a+9 by omega]
    rfl
  refine ⟨5,.inr rfl,if_pos rfl,fun _ ne => if_neg ne,?_,?_⟩
  · rw [show a+13-↑(5:Nat)=a+8 by omega]
    rfl
  rw [branch,if_neg b,show a+13-↑(5:Nat)=a+8 by omega]
  rfl

theorem Core.causal (h : Core x a) (e : Rise x a k) :
    Exchange (run x (11*k)) a := by
  apply (h.hold k).exchange
  · rw [←run_add];exact e.1
  rw [←run_add,show 11*k+16=11*(k+1)+5 by omega]
  exact e.2

theorem Core.feedback (h : Core x a) (k : Nat) :
    ∃ j, k≤j ∧ j≤k+7 ∧ Rise x a j ∧ Exchange (run x (11*j)) a := by
  obtain ⟨j,lo,hi,e⟩ := h.rise k
  exact ⟨j,lo,hi,e,h.causal e⟩

end Rule30.Rotor.Front.Pair.Compass.DoubleTape.Receiver.Rhythm
