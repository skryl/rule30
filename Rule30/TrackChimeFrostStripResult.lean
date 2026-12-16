import Rule30.TrackChimeFrostStripSite

/-! Uniform auxiliary initialization and repeated stationary reports.
This is a larger-alphabet observer of Rule 30. It does not prove a
binary detector on the unassisted rule. -/
namespace Rule30.TrackChime.Frost.Strip
open HiddenTile.Ivy.Fifo (Word)
open Divider (origin Wire Train)
set_option Elab.async false
set_option maxHeartbeats 500000

variable (p : CTS.Program) (w : Word)

theorem restored (t : Nat) (i : Int)
    (h : (orbit p (raw p w) (t+17) i).2.2=.inr (save (running p w t i))) :
    hot (orbit p (raw p w) (t+17) i)=running p w t i := by
  rw [hot,h,samples,lag,←projection p w]
  rfl

theorem live (t : Nat) (i : Int) :
    (orbit p (raw p w) (t+17) i).2.2=.inr (save (running p w t i)) := by
  induction t generalizing i with
  | zero => exact readyAt _ _ _
  | succ t ih =>
    rw [show t+1+17=t+17+1 by omega,ordinary,step]
    simp only [logic,ih,restored _ _ _ _ (ih _),next]

theorem reads (t : Nat) (i : Int) :
    heard (orbit p (raw p w) (t+17) i)=alarm (running p w t i) := by
  rw [heard,live]
  rfl

theorem reports (cut : Nat) :
    (∃t,cut≤t ∧ heard (orbit p (raw p w) t 0)=true) ↔
      Halts CTS.next CTS.halted (CTS.initial p w) := by
  constructor
  · rintro ⟨t,_,a⟩
    by_cases e : t<17
    · rw [silent _ _ _ e] at a;contradiction
    rw [show t=t-17+17 by omega,reads] at a
    exact (result p w).mp ⟨_,a⟩
  intro h
  obtain ⟨t,l,a⟩ := (repeated p w cut).mpr h
  exact ⟨t+17,by omega,by rw [reads,a]⟩

theorem rings :
    (∃t,heard (orbit p (raw p w) t 0)=true) ↔
      Halts CTS.next CTS.halted (CTS.initial p w) := by
  simpa using reports p w 0

theorem exterior (i : Int) (h : i<15 ∨ 2*↑(span p w)+14<i) :
    start p (raw p w) i=make p false := by
  simp [start,raw,show ¬(15≤i ∧ i<2*↑(span p w)+15) by omega]

variable {n : Nat} (q : Fin n → Two.Instr (Fin n)) (s : Two.Config (Fin n))

def input := raw Penta.Fixed.source (Penta.Fixed.input q s)

theorem universal :
    (∃t,heard (orbit Penta.Fixed.source (input q s) t 0)=true) ↔
      Halts (Two.step q) (Two.stopped q) s :=
  (rings Penta.Fixed.source (Penta.Fixed.input q s)).trans (Penta.Fixed.correct q s)

theorem skipped (cut : Nat) :
    (∃t,cut≤t ∧ heard (orbit Penta.Fixed.source (input q s) t 0)=true) ↔
      Halts (Two.step q) (Two.stopped q) s :=
  (reports Penta.Fixed.source (Penta.Fixed.input q s) cut).trans (Penta.Fixed.correct q s)

end Rule30.TrackChime.Frost.Strip
