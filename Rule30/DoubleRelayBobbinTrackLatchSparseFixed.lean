import Rule30.DoubleRelayBobbinTrackLatchSparse
import Rule30.DoubleRelayBobbinTrackLatchTiming

/-! Every infinite subsequence of the absolute launch times suffices.
No known phase, start date or upper bound on deletions is required. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Latch
open HiddenTile.Ivy.Fifo (Word)
open Interval
set_option Elab.async false

variable {r : Nat → Nat} {n : Nat} (p : Fin n → Two.Instr (Fin n)) (s : Two.Config (Fin n))

theorem Interval.once {P v : Word} {H : Prop} (h : Emitter P v H)
    (b : ∀i,r i<r (i+1)) (a e t : Nat) :
    (∃i,t≤i ∧ Interval.report (received (table P) (Weave.input v) r a e) i) ↔ H := by
  constructor
  · rintro ⟨i,_,d⟩
    exact small h _ ((detects h b a e i).mp d)
  intro g
  obtain ⟨j,d⟩ := (persistent h b a e).mpr g
  exact ⟨t+j,by omega,d _ (by omega)⟩

theorem Fixed.sparse (b : ∀i,r i<r (i+1)) (a e t : Nat) :
    (∃i,t≤i ∧ Interval.report (received Fixed.program (Fixed.tape p s) r a e) i) ↔
      Halts (Two.step p) (Two.stopped p) s := once (Fixed.correct p s) b a e t

theorem Fixed.eventually (b : ∀i,r i<r (i+1)) (a e : Nat) :
    (∃j,∀i,j≤i → Interval.report (received Fixed.program (Fixed.tape p s) r a e) i) ↔
      Halts (Two.step p) (Two.stopped p) s := persistent (Fixed.correct p s) b a e

theorem Script.sparse (b : ∀i,r i<r (i+1)) (a e t : Nat) :
    (∃i,t≤i ∧ Interval.report (received Script.program (Script.tape p s) r a e) i) ↔
      Halts (Two.step p) (Two.stopped p) s := once (Script.correct p s) b a e t

theorem Script.eventually (b : ∀i,r i<r (i+1)) (a e : Nat) :
    (∃j,∀i,j≤i → Interval.report (received Script.program (Script.tape p s) r a e) i) ↔
      Halts (Two.step p) (Two.stopped p) s := persistent (Script.correct p s) b a e

end Rule30.DoubleRelay.Bobbin.Track.Latch
