import Rule30.WatchHeadCanalTwinNorFIFOFit

/-! Exact first empty command and all three infinite source orbits.
No bound on the initial length or number of generated zeros. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.TwinNor.FIFO
open Meter.Thirteen
open Compass.Pulse (Word)
open Flare.Focus.Path (state)
set_option Elab.async false

def commands (n : Nat) := 12*n+9
def current (n : Nat) (a b : Bool) := state Cycle.program (tape n a b)
def halt (n : Nat) (a b : Bool) :=
  Halts CTS.next CTS.halted (CTS.initial Cycle.program (tape n a b))

theorem after (n : Nat) (a b : Bool) (i : Nat) :
    current n a b (commands n+i)=Cycle.current (a,b) i := by
  have h := (fitted n a b).future i
  rw [(sizes n).2.2,show 3*(4*n+3)=commands n by unfold commands;omega] at h
  exact h

theorem prior (n : Nat) (a b : Bool) (i : Nat) (l : i<commands n) :
    ¬CTS.halted (current n a b i) :=
  (fitted n a b).before (by rw [(sizes n).2.2];unfold commands at l;omega)

theorem outcome (n : Nat) (a b : Bool) : halt n a b ↔ Cycle.halt (a,b) := by
  constructor
  · rintro ⟨j,h⟩
    by_cases l : j<commands n
    · exact False.elim (prior n a b j l h)
    obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt l)
    exact ⟨i,by change CTS.halted (Cycle.current (a,b) i);rw [←after n];exact h⟩
  rintro ⟨i,h⟩
  exact ⟨commands n+i,by change CTS.halted (current n a b _);rw [after];exact h⟩

theorem criterion (n : Nat) (a b : Bool) : halt n a b ↔ a=true ∧ b=true := by
  rw [outcome,Cycle.outcome]
  cases a <;> cases b <;> decide

theorem first (n : Nat) (a b : Bool) (h : halt n a b) :
    FirstAt (fun i => CTS.halted (current n a b i)) (12*n+20) := by
  obtain ⟨rfl,rfl⟩ := (criterion n a b).mp h
  rw [show 12*n+20=commands n+11 by unfold commands;omega]
  constructor
  · change CTS.halted (current n true true (commands n+11))
    rw [after];exact Cycle.terminal.2.2.2
  intro i l
  by_cases e : i<commands n
  · exact prior _ _ _ _ e
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt e)
  change ¬CTS.halted (current n true true (commands n+j))
  rw [after]
  exact Cycle.early _ j (by omega)

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.TwinNor.FIFO
