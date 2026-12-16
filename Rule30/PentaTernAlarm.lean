import Rule30.PentaTernOrbit

namespace Rule30.Penta.Tern
open Rule30.Two.Feedback
open Rule30.Two.Feedback.Five (eval compose)
open Cord (Ready symbol record beam)
open Triad (Token)
open Counter (Program)
set_option Elab.async false
set_option maxRecDepth 4096
variable {α Q : Type} {s : Digit} {q b c : Bool} {x : Row}
variable [DecidableEq Q] {p : Program Q}
variable {S : List (Label Q)} {a : Slot Q} {L : Tape Q}
variable {s₀ : Two.Config Q} {f : Points Q}

/-- A fixed finite spacetime pattern relative to the time of completion.
Setting all ages to zero permits a horizontal detector. -/
structure Alarm where
  taps : List (Nat × Int × Bool)
  nonempty : taps ≠ []

def Alarm.shows (d : Alarm) (x : Row) (t : Nat) :=
  ∀w∈d.taps,w.1≤t ∧ run x (t-w.1) w.2.1=w.2.2

def Alarm.sounds (d : Alarm) (x : Row) := ∃t,d.shows x t

def instant (p : Program Q) (S : List (Label Q)) (j : Nat) :=
  39*(ticks p S*j+checkAt p S)+8

/-- No false alarms at any tick. A finite initial loss of reports
is harmless. Both sides observe the same orbit. -/
structure Receives (p : Program Q) (S : List (Label Q)) (d : Alarm) (x : Row) : Prop where
  safe : ∀t,d.shows x t → ∃j,instant p S j≤t ∧ pulse p S x j=true
  hears : ∃n,∀j,n≤j → pulse p S x j=true →
    ∃t,instant p S j≤t ∧ d.shows x t

theorem reports (h : Covers S) (m : Mount p S s₀ x) :
    (∀n,∃j,n≤j ∧ pulse p S x j=true) ↔ ∃j,pulse p S x j=true := by
  simp only [measuredHalt h m]
  exact repeats h (actual p S s₀)


theorem heard {d : Alarm} (h : Covers S) (m : Mount p S s₀ x) (a : Receives p S d x) :
    d.sounds x ↔ ∃j,pulse p S x j=true := by
  constructor
  · rintro ⟨t,l⟩
    obtain ⟨j,_,g⟩ := a.safe t l
    exact ⟨j,g⟩
  intro e
  obtain ⟨n,u⟩ := a.hears
  obtain ⟨j,l,b⟩ := (reports h m).mpr e n
  obtain ⟨t,_,r⟩ := u j l b
  exact ⟨t,r⟩

open DoubleRelay.Bobbin

theorem moving (p : Two.CM.Table) (σ : Two.CM.State)
    (m : Mount Universal.program (alphabet Universal.size) (Triad.instanceFor p σ) x) :
    (∃j,pulse Universal.program (alphabet Universal.size) x j=true) ↔
      Two.CM.Terminates p σ := by
  simp only [measuredHalt (all _) m]
  exact universal p σ

theorem stationary (p : Two.CM.Table) (σ : Two.CM.State) (d : Alarm)
    (m : Mount Universal.program (alphabet Universal.size) (Triad.instanceFor p σ) x)
    (a : Receives Universal.program (alphabet Universal.size) d x) :
    d.sounds x ↔ Two.CM.Terminates p σ :=
  (heard (all _) m a).trans (moving p σ m)


end Rule30.Penta.Tern
