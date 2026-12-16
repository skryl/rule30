import Rule30.WatchHeadCanalTwinNorTimingFamily

/-! On a common length the first empty tape occurs at 12n+23
or 12n+26, or it never occurs. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.TwinNor.Timing
open Meter.Thirteen
open Flare.Focus.Path (state)
set_option Elab.async false

def commands (n : Nat) := 3*count n
def current (n : Nat) (a b : Bool) := state Cycle.program (tape n a b)
def halt (n : Nat) (a b : Bool) :=
  Halts CTS.next CTS.halted (CTS.initial Cycle.program (tape n a b))
def stop (n : Nat) (a : Bool) := 12*n+23+3*a.toNat

theorem boundaryState (n : Nat) (a b : Bool) :
    current n a b (3*boundary n)=CTS.initial Cycle.program (pending n a b) := by
  have u := (staged n a b).endState
  rw [(sizes n).1] at u
  exact u

theorem generated (n : Nat) (a b : Bool) :
    current n a b (3*boundary n+3)=
      CTS.initial Cycle.program (FIFO.blank (3*n)++Split.input (a,b)) := by
  have h := (staged n a b).future 3
  rw [(sizes n).1] at h
  have g := FIFO.three Write.zero (b,a) (FIFO.blank (3*n)++[a,true,b])
  rw [List.append_assoc] at g
  exact h.trans g

theorem future (n : Nat) (a b : Bool) (i : Nat) :
    current n a b (commands n+i)=Split.current (a,b) i := by
  have h := (fits n a b).future i
  rw [(sizes n).2.2] at h
  exact h

theorem before (n : Nat) (a b : Bool) (i : Nat) (l : i<commands n) :
    ¬CTS.halted (current n a b i) :=
  (fits n a b).before (by rw [(sizes n).2.2];exact l)

theorem outcome (n : Nat) (a b : Bool) : halt n a b ↔ Split.halt (a,b) := by
  constructor
  · rintro ⟨i,h⟩
    by_cases l : i<commands n
    · exact False.elim (before n a b i l h)
    obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt l)
    exact ⟨j,by change CTS.halted (Split.current (a,b) j);rw [←future n];exact h⟩
  rintro ⟨j,h⟩
  exact ⟨commands n+j,by change CTS.halted (current n a b _);rw [future];exact h⟩

theorem criterion (n : Nat) (a b : Bool) : halt n a b ↔ b=true :=
  (outcome n a b).trans (Split.outcome _)

theorem first (n : Nat) (a : Bool) :
    FirstAt (fun i => CTS.halted (current n a true i)) (stop n a) := by
  rw [show stop n a=commands n+Split.stop a by
    cases a <;> simp [stop,commands,count,Split.stop] <;> omega]
  constructor
  · change CTS.halted (current n a true (commands n+Split.stop a))
    rw [future];exact (Split.first a).1
  intro i l
  by_cases e : i<commands n
  · exact before _ _ _ _ e
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt e)
  change ¬CTS.halted (current n a true (commands n+j))
  rw [future]
  exact (Split.first a).2 j (by omega)

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.TwinNor.Timing
