import Rule30.DoubleTapeDispatchCross

/-! With one of the two controls high, both outgoing carries appear
again after 28 ticks. At this phase the selected carry is itself
persistent physical state on the same left-moving line. -/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape.Receiver.Wave.Dispatch
open Ruler
set_option Elab.async false

def address (j : Int) (q : Bool) := j+pivot q-70
def raw (y : Row) (j : Int) (q : Bool) := !y (address j q)
def wire (y : Row) (j : Int) (q : Bool) := raw (frame y 28) j q
def toggle (y : Row) (j : Int) (q : Bool) :=
  Direction.Cascade.force (frame y 28) (address j q) (wire y j q)

variable {x y : Row} {j : Int} {q p : Bool}

theorem Live.copy (h : Live y j q p) (c : Bool) :
    let z := set y j (!c) c
    wire z j false=carryA z j ∧ wire z j true=carryB z j := by
  let z := set y j (!c) c
  have f := set.fits h.1 (!c) c
  obtain ⟨_,_,_,_,_,_,a,b⟩ := h.dual.2 (!c) c
  have t (q p c : Bool) :
      let w := evolve (patched q p (!c) c) 28
      (!w.testBit 205)=(leftBit q p && (!c)) ∧
      (!w.testBit 218)=(rightBit q p && c) := by decide +revert +kernel
  dsimp only
  rw [a,b,wire,wire,raw,raw,address,address,
    show j+pivot false-70=j+↑(205:Nat) by simp [pivot];omega,
    show j+pivot true-70=j+↑(218:Nat) by simp [pivot];omega,
    read f 28 _ (by decide),read f 28 _ (by decide)]
  exact t q p c

theorem Live.copies (h : Live y j q p) :
    Dispatch.wire y j false=carryA y j ∧ Dispatch.wire y j true=carryB y j := by
  have c := h.copy q
  have same : set y j (!q) q=y := by
    have eq : y (j+262)=(!q) :=
      (Bool.not_not _).symm.trans (congrArg Bool.not h.dual.1.2.2.2.1)
    funext i
    by_cases a : i=j+247
    · subst i
      rw [set,Direction.Cascade.force,if_neg (by omega),Direction.Cascade.force,if_pos rfl]
      exact h.dual.1.2.2.1.symm
    by_cases b : i=j+262
    · subst i
      rw [set,Direction.Cascade.force,if_pos rfl,eq]
    exact set.outside _ _ _ _ _ a b
  dsimp only at c
  rwa [same] at c

theorem Live.outgoing (h : Live y j q p) : wire y j q=p := by
  obtain ⟨_,_,_,_,_,_,a,b⟩ := h.dual.1
  cases q with
  | false => rw [h.copies.1,a];cases p <;> rfl
  | true => rw [h.copies.2,b];cases p <;> rfl

theorem toggle.changes (y : Row) (j : Int) (q : Bool) :
    raw (toggle y j q) j q=(!wire y j q) ∧
    ∀ i≠address j q, toggle y j q i=frame y 28 i :=
  ⟨by rw [raw,toggle,Direction.Cascade.force,if_pos rfl],fun _ ne => if_neg ne⟩

private def altered (q p : Bool) := evolve (lamp q p) 28 ^^^ 2^(pivot q-70)

private theorem table (q p : Bool) :
    ((evolve (altered q p) 4).testBit (pivot q-78) ^^ q)=(!p) ∧
    (evolve (altered q p) 5).testBit (pivot q-80)=p ∧
    (!(evolve (packet q p) 3).testBit (pivot q-6))=p := by
  decide +revert +kernel

theorem rawThree (f : Fits x j (pivot q+1) (packet q p)) :
    (!frame x 3 (j+pivot q-6))=p := by
  have := pivot.bounds q
  rw [show j+pivot q-6=j+↑(pivot q-6:Nat) by omega,read f _ _ (by omega)]
  exact (table q p).2.2

private theorem written (h : Live y j q p) :
    Fits (toggle y j q) j 235 (altered q p) := by
  intro i hi
  have := pivot.bounds q
  rw [altered,Nat.testBit_xor,Nat.testBit_two_pow,←read h.1 28 i (by omega)]
  by_cases same : pivot q-70=i
  · rw [decide_eq_true same,Bool.xor_true,show j+i=address j q by unfold address;omega,
      toggle,Direction.Cascade.force,if_pos rfl]
    rfl
  rw [decide_eq_false same,Bool.xor_false]
  exact (toggle.changes _ _ _).2 _ (by unfold address;omega)

theorem Live.afterEdit (h : Live y j q p) :
    let z := toggle y j q
    active (frame z 4) (j-64) q=(!p) ∧ Tail (frame z 5) (j-80) ∧
    Fits (frame z 5) (j-80) (pivot q+1) (packet q p) := by
  let z := toggle y j q
  have bounds := pivot.bounds q
  have f := written h
  have n : Tail (frame y (28+5)) (j-80) ∧
      Fits (frame y (28+5)) (j-80) 305 (packet q (!p)) := by
    have t := (h.run 4).2
    rw [←Ruler.add,show edge j 4-16=j-80 by unfold edge;omega,
      show 8*4+1=28+5 by rfl,show cycle p 4=p by cases p <;> decide] at t
    exact t
  rw [Ruler.add] at n
  have low (i : Int) (hi : i<j-80+pivot q) : frame z 5 i=frame (frame y 28) 5 i := by
    apply light_cone
    intro u _ _
    exact (toggle.changes _ _ _).2 u (by unfold address;omega)
  refine ⟨?_,?_,?_⟩
  · rw [active,site,show j-64+pivot q-14=j+↑(pivot q-78:Nat) by omega,
      read f _ _ (by omega)]
    exact (table q p).1
  · intro m
    apply (n.1 m).copy
    · intro i _ _
      exact low i (by omega)
    have guard := n.1.head.2
    rw [show j-80-16+17=j-80+1 by omega] at guard
    exact (low _ (by omega)).trans guard
  intro i hi
  by_cases lt : i<pivot q
  · exact (low (j-80+i) (by omega)).trans ((n.2 i (by omega)).trans (shared _ _ _ i lt))
  rw [show i=pivot q by omega,show j-80+pivot q=j+↑(pivot q-80:Nat) by omega,
    read f _ _ (by omega),(table q p).2.1,(pattern q p).2.1]

end Rule30.Rotor.Front.Pair.Compass.DoubleTape.Receiver.Wave.Dispatch
