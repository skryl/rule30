import Rule30.ForwardLoomBobbinRingCheck

/-! The table checks count every binary bit written before the
common writer. They start inside one known plate and the prefix
proof restores the contribution of the earlier whole plates. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Gear.Ring
set_option Elab.async false
open HiddenTile.Ivy.Fifo (Word line)

theorem addTally {p q : Digit} {u v : Word} (h : Part p u q v) (w : Word) :
    tally p (u++w) = v.length+tally q w := by
  rw [tally,scan.append,h.endAt,pre]
  change (children ((scan p u).ones++(scan q w).ones)).length=_
  rw [children,List.flatMap_append,←children,←children,h.next,List.length_append]
  rfl

theorem facts (i : Index) (c : Pair) :
    (cell i false c)[port i]?=some (answer c) ∧
    (cell i false c)[writer i]?=some true ∧
    tally (phi i) ((cell i false c).take (writer i))=cursor i c := by
  have h := checked i c
  simp only [card,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq,target] at h
  obtain ⟨⟨⟨⟨l,r⟩,h1⟩,h2⟩,h3⟩ := h
  obtain ⟨y,e⟩ := piece i c
  have g := (dates i).1
  rw [e]
  refine ⟨?_,?_,?_⟩
  · rw [List.getElem?_append_right (by rw [count];omega),count,
      List.getElem?_append_left (by rw [sizes];omega)]
    exact h1
  · rw [List.getElem?_append_right (by rw [count];omega),count,
      List.getElem?_append_left (by rw [sizes];omega)]
    exact h2
  rw [show writer i=(front i c).length+(writer i-shift i c) by rw [count];omega,
    List.take_append,List.take_append_of_le_length (by rw [sizes];omega),
    addTally (ready i c),count]
  exact h3

end Rule30.ForwardLoom.Bobbin.Fifo.Gear.Ring
