import Rule30.ForwardLoomReelDrain
import Rule30.ForwardLoomReelAppend
import Rule30.ForwardLoomReelRaw

/-! An arbitrarily long clock-strip FIFO with a fixed read head.
Ordinary Rule 30 supplies the shift and exposes the end record.
A new appendant requires an intervention or a different format. -/
namespace Rule30.ForwardLoom.Reel

theorem fifo (w : Word) :
    let x := code.row w
    State x w ∧
    (∀t b,(alert (.data b)).fires (run x t) ↔ ∃k,t=period*k ∧ w[k]?=some b) ∧
    (∀t,(alert .last).fires (run x t) ↔ t=period*w.length) ∧
    (∀t,period*w.length<t → ∀a,a≠.empty → ¬(alert a).fires (run x t)) ∧
    (∀k v,State (run x (period*k)) v ↔ k+v.length=w.length ∧ v=w.drop k) := by
  have h := starts w
  refine ⟨h,h.letter,h.endTime,h.silent,?_⟩
  intro k v
  refine ⟨fun g => h.exclusive g,?_⟩
  rintro ⟨e,rfl⟩
  exact h.after (by omega)

theorem allPorts (s : Stream) (extra : Labels) (t : Nat) (j : Int) (a : Record) :
    let x := row (tracks s extra)
    (alert a).fires (look (run x t) j) ↔ ∃k,t=period*k ∧ s (↑k-j)=a :=
  (installed s extra).station t j a

end Rule30.ForwardLoom.Reel
