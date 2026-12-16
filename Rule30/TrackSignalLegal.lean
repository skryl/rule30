import Rule30.TrackSignalGap

namespace Rule30.TrackSignal
open HiddenTile.Ivy.Fifo (Word)
open DoubleRelay.Bobbin
open Weave (Machine Stops)
open Track (machine thin)
set_option maxRecDepth 8192
set_option Elab.async false

/-! Validity of every intermediate FIFO tape. There is no
alignment test or restriction to a subsequence of passes. -/

def table (P : Word) := Weave.program (machine P).compile
def origin (P w : Word) := CTS.initial (table P) (Weave.input w)
def atRank (P w : Word) (j : Nat) := iterateSource CTS.next (origin P w) j

variable {P : Word}

theorem arms (p : P≠[]) (i : Fin (table P).size) : Complete ((table P).rules i) := by
  have v : i.val<8 := i.isLt
  have h : i=⟨0,by change _<8;decide⟩ ∨ i=⟨1,by change _<8;decide⟩ ∨ i=⟨2,by change _<8;decide⟩ ∨
      i=⟨3,by change _<8;decide⟩ ∨ i=⟨4,by change _<8;decide⟩ ∨ i=⟨5,by change _<8;decide⟩ ∨
      i=⟨6,by change _<8;decide⟩ ∨ i=⟨7,by change _<8;decide⟩ := by
    simp only [Fin.ext_iff]
    omega
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact taggedSafe [false] (by decide)
  · exact taggedSafe [true] (by decide)
  · exact input [false]
  · exact input [true]
  · exact taggedSafe [false] (by decide)
  · change Complete (Weave.middle (((P.map some++[none])++[])++[]))
    rw [List.append_nil,List.append_nil]
    exact taggedSafe P p
  · exact blank
  · exact blank

theorem next (p : P≠[]) (s : CTS.Config (table P)) (h : Legal s.tape) :
    Legal (CTS.next s).tape := by
  obtain ⟨i,w⟩ := s
  obtain ⟨d,u⟩ := h
  cases w with
  | nil => exact ⟨_,u⟩
  | cons b w =>
    cases b
    · exact ⟨d+1,u⟩
    exact ⟨0,Safe.append u.2 (arms p i)⟩

theorem legal (p : P≠[]) (w : Word) (j : Nat) : Legal (atRank P w j).tape := by
  have g (s : CTS.Config (table P)) (h : Legal s.tape) :
      Legal (iterateSource CTS.next s j).tape := by
    induction j generalizing s with
    | zero => exact h
    | succ j ih => exact ih _ (next p s h)
  exact g (origin P w) ⟨0,input w 0 (by decide)⟩

end Rule30.TrackSignal
