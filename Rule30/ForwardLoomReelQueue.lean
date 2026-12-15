import Rule30.ForwardLoomReelDetector
import Rule30.ForwardLoomReelCode

/-! A read-only queue on a stationary head. Discarded records
continue into positive positions. Nothing beyond the end can
introduce another letter or end marker at the head. -/
namespace Rule30.ForwardLoom.Reel

def State (x : Row) (w : Word) :=
  ∃ f s,x=row f ∧ Has f s ∧ ∀n : Nat,s n=item w n

variable {w : Word} {x : Row} {k : Nat}

theorem starts (w : Word) : State (code.row w) w :=
  ⟨_,_,encoded w,plainHas _,listItem w⟩

theorem item_drop (l : k≤w.length) (n : Nat) : item w (n+k)=item (w.drop k) n := by
  have h := List.length_drop (l := w) (i := k)
  rw [item,item]
  split
  · rw [dif_pos (by omega),List.getElem_drop]
    congr 2;omega
  rw [dif_neg (by omega)]
  split
  · rw [if_pos (by omega)]
  rw [if_neg (by omega)]

theorem State.after (h : State x w) (l : k≤w.length) :
    State (run x (period*k)) (w.drop k) := by
  obtain ⟨f,s,rfl,g,q⟩ := h
  refine ⟨_,_,conveyor _ _,g.moved k,?_⟩
  intro n
  rw [advance,←Int.natCast_add,q,item_drop l]

theorem State.event (h : State x w) (t : Nat) (a : Record) :
    (alert a).fires (run x t) ↔ ∃k,t=period*k ∧ item w k=a := by
  obtain ⟨f,s,rfl,g,q⟩ := h
  simp only [g.detect,q]

theorem State.letter (h : State x w) (t : Nat) (b : Bool) :
    (alert (.data b)).fires (run x t) ↔ ∃k,t=period*k ∧ w[k]?=some b := by
  rw [h.event]
  apply exists_congr
  intro k
  rw [item]
  split
  · rename_i l;rw [List.getElem?_eq_getElem l];simp
  rw [List.getElem?_eq_none (by omega)];split <;> simp

theorem State.endTime (h : State x w) (t : Nat) :
    (alert .last).fires (run x t) ↔ t=period*w.length := by
  rw [h.event]
  constructor
  · rintro ⟨k,rfl,e⟩
    rw [item] at e
    split at e
    · contradiction
    split at e
    · congr 1
    contradiction
  rintro rfl
  exact ⟨_,rfl,by simp [item]⟩

theorem State.silent (h : State x w) (t : Nat) (p : period*w.length<t)
    (a : Record) (l : a≠.empty) : ¬ (alert a).fires (run x t) := by
  rw [h.event]
  rintro ⟨k,rfl,e⟩
  unfold period at p
  apply l
  rw [←e,item,dif_neg (by omega),if_neg (by omega)]

end Rule30.ForwardLoom.Reel
