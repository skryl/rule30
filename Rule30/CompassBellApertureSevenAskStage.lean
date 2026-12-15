import Rule30.CompassBellApertureSevenAskWalk

namespace Rule30.Watched.Control.Seven.Edge.Ask

def size (a : Bool) := if a then 30 else 15

theorem measured (a : Bool) : (word a).length=size a := by cases a <;> rfl

theorem low (a : Bool) (j : Nat) (u : j<(word a).length) :
    (word a)[j]=false ↔ j=0 ∨ (a=false ∧ j=2) := by
  have r : ∀ k : Fin (word a).length,(word a)[k.val]=false ↔
      k.val=0 ∨ (a=false ∧ k.val=2) := by cases a <;> decide +kernel
  exact r ⟨j,u⟩

theorem window {s : Row} {a : Bool}
    (h : ∀ j (u : j<(word a).length),run s j 0=(word a)[j])
    (k : run s (word a).length 0=false) {i : Nat} (u : i<(word a).length) :
    gate (run s i) ↔ a=true ∧ i=9 := by
  have z := measured a
  unfold size at z
  constructor
  · rintro ⟨l,d⟩
    rw [←run_add] at d
    have p : i+21≤(word a).length := by
      apply Nat.le_of_not_gt
      intro v
      have y := l ((word a).length-i) (by omega)
      rw [←run_add,Nat.add_sub_of_le (Nat.le_of_lt u),k] at y
      contradiction
    have r : i+21=(word a).length := by
      by_cases g : i+21=(word a).length
      · exact g
      have w := (low a (i+21) (by omega)).mp ((h _ (by omega)).symm.trans d)
      omega
    cases a <;> simp_all
  rintro ⟨rfl,rfl⟩
  have g : (word true).length=30 := rfl
  refine ⟨?_,by rw [←run_add];exact k⟩
  intro j l
  rw [←run_add,h _ (by omega)]
  have y := low true (9+j) (by omega)
  cases e : (word true)[9+j]
  · have := y.mp e;simp at this
  rfl

def pulse (a : Bool) (j : Nat) := decide (j≠0 ∧ (a=true ∨ j≠2))

theorem command (a : Bool) (j : Nat) (u : j<(word a).length) :
    (word a)[j]=pulse a j := by
  have h : ∀ i : Fin (word a).length,(word a)[i.val]=pulse a i.val := by
    cases a <;> decide +kernel
  exact h ⟨j,u⟩

def Good (s : Row) (t : Nat) (b : Bool) (p : Prop) :=
  run s t 0=b ∧ (detector.fires (run s t) ↔ t%15=9 ∧ run s t 3=true) ∧
    (detector.fires (run s t) ↔ p)

theorem stage {b : Bool} {x : Nat} (a : Bool) (r : Rail) (f : r 0=false)
    (h : accept b x) :
    let s := build (load (word a) r) x
    (∃ y,accept (transition a b) y ∧ run s (size a)=build r y) ∧
      ∀ j<size a,Good s j (pulse a j) (a=true ∧ b=true ∧ j=9) := by
  obtain ⟨⟨y,z,d⟩,w⟩ := execute a r h
  let s := build (load (word a) r) x
  have m : run s (word a).length 0=false := by
    unfold s
    rw [d,Control.center,f]
  rw [measured] at d
  refine ⟨⟨y,z,d⟩,?_⟩
  intro j v
  have u : j<(word a).length := by rw [measured];exact v
  obtain ⟨l,k,q⟩ := w j u
  have g := window (fun i e => (w i e).1) m u
  change Good s _ _ _
  rw [Good,wordTest,g]
  refine ⟨l.trans (command _ _ _),?_⟩
  by_cases r0 : j=9
  · subst j
    obtain ⟨l,w⟩ := k rfl
    cases a <;> cases b <;> simp_all [s]
  have n (e : j%15=9) : j=24 := by unfold size at v;split at v <;> omega
  exact ⟨iff_of_false (fun p => r0 p.1.2) (fun p => Bool.false_ne_true
    ((q (n p.1)).symm.trans p.2)),
    iff_of_false (fun p => r0 p.1.2) (fun p => r0 p.2.2)⟩

end Rule30.Watched.Control.Seven.Edge.Ask
