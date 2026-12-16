import Rule30.TrackSpanOrigin

namespace Rule30.TrackSignal.Span
open Rotor.Front.Pair.Compass hiding after bit
open Queue.Fast (Clock raw shape)
open Queue.Binary (age body)
open HiddenTile.Ivy.Fifo (Word)
open DoubleRelay.Bobbin
open Ruler (frame)
set_option maxRecDepth 8192
set_option Elab.async false

/-! Every nonempty reachable tape ends low. This makes the two
extreme set-bit positions of the span sufficient, even when
the tape length changes. -/

def Closed (w : Word) := w=[] ∨ ∃u,w=u++[false]

theorem Closed.append {u v : Word} (a : Closed u) (b : Closed v) : Closed (u++v) := by
  rcases b with h|⟨z,h⟩
  · rwa [h,List.append_nil]
  exact Or.inr ⟨u++z,by rw [h,List.append_assoc]⟩

theorem Closed.tail {b : Bool} {u : Word} (a : Closed (b::u)) : Closed u := by
  rcases a with h|⟨z,h⟩
  · cases h
  cases z with
  | nil => exact Or.inl (List.cons.inj h).2
  | cons x z => exact Or.inr ⟨z,(List.cons.inj h).2⟩

theorem loaded (w : Word) : Closed (Weave.input w) := by
  induction w with
  | nil => exact Or.inl rfl
  | cons b w ih =>
    rw [Weave.input,List.flatMap_cons]
    apply Closed.append _ ih
    exact Or.inr ⟨[!b,b,false,false,false,false,false],by cases b <;> rfl⟩

theorem opened (w : Word) : Closed (tagged w) := by
  rw [tagged,Weave.middle,List.flatMap_append]
  exact Or.inr ⟨(w.map some).flatMap Weave.record++[false,false,false],by
    rw [List.append_assoc];rfl⟩

variable (P : Word)

theorem endings (i : Fin (table P).size) : Closed ((table P).rules i) := by
  have v : i.val<8 := i.isLt
  have h : i=⟨0,by change _<8;decide⟩ ∨ i=⟨1,by change _<8;decide⟩ ∨ i=⟨2,by change _<8;decide⟩ ∨
      i=⟨3,by change _<8;decide⟩ ∨ i=⟨4,by change _<8;decide⟩ ∨ i=⟨5,by change _<8;decide⟩ ∨
      i=⟨6,by change _<8;decide⟩ ∨ i=⟨7,by change _<8;decide⟩ := by
    simp only [Fin.ext_iff]
    omega
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact opened [false]
  · exact opened [true]
  · exact loaded [false]
  · exact loaded [true]
  · exact opened [false]
  · change Closed (Weave.middle (((P.map some++[none])++[])++[]))
    rw [List.append_nil,List.append_nil]
    exact opened P
  · exact Or.inl rfl
  · exact Or.inl rfl

theorem next (s : CTS.Config (table P)) (h : Closed s.tape) :
    Closed (CTS.next s).tape := by
  obtain ⟨i,w⟩ := s
  change Closed w at h
  cases w with
  | nil => exact h
  | cons b w =>
    cases b
    · exact h.tail
    exact h.tail.append (endings P i)

theorem closed (w : Word) (j : Nat) : Closed (atRank P w j).tape := by
  have g (s : CTS.Config (table P)) (h : Closed s.tape) :
      Closed (iterateSource CTS.next s j).tape := by
    induction j generalizing s with
    | zero => exact h
    | succ j ih => exact ih _ (next P s h)
  exact g (origin P w) (loaded w)

end Rule30.TrackSignal.Span
