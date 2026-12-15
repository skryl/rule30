import Rule30.WatchHeadCanalSpindleSource
import Rule30.WatchHeadCanalSpindleAlarm

/-! Positive-duration simulation. Each live command uses the exact
duration of its raw Queue move. Exhausted tapes stutter in silence. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Spindle
open Watched.Control.Seven.Edge.Sound (alarmBit)
open Flare.Focus.Path (successor)
open Compass.Pulse (Word)

def Path (s : Case) (i : Nat) :=
  ∀ j<i,¬CTS.halted (current s j) ∧ ¬target.marked (current s j)

def reach (s : Case) (i : Nat) := run (start s) (tick s i)

inductive Rel : CTS.Config program → Row → Prop where
  | launch (s : Case) (i : Nat) (p : Path s i) : Rel (current s i) (reach s i)
  | spent {c : CTS.Config program} {x : Row} (h : CTS.halted c)
      (q : ¬alarmBit.eventually x) : Rel c x

variable {s : Case} {i : Nat} {c : CTS.Config program} {x : Row}

theorem after (h : positive s=true) : contact s<arrival s := by
  cases s with
  | empty => first | decide +kernel | cases h
  | one a => cases a <;> first | decide +kernel | cases h
  | pair a b => cases a <;> cases b <;> first | decide +kernel | cases h
  | triple a b c => cases a <;> cases b <;> cases c <;> first | decide +kernel | cases h

theorem clear (p : Path s i) (t : Nat) (l : t≤tick s i) :
    ¬alarmBit.fires (run (start s) t) := by
  cases h : positive s
  · exact fun f => (forever s h).safe.1 ⟨_,f⟩
  apply (sound s h).first.2
  have u : i≤command s := Nat.le_of_not_lt fun r => (p _ r).2 (skips s h).1
  apply Nat.lt_of_le_of_lt _ (after h)
  rw [←trueTime s h]
  apply Nat.le_trans l
  rcases Nat.lt_or_eq_of_le u with b|b
  · exact Nat.le_of_lt (Binary.earlier (loaded s) (w:=tape s) rfl
      (fun j a => active s h j (by omega)) b)
  rw [b];exact Nat.le_refl _

theorem finish (a : Rel c x) (f : target.marked c) : alarmBit.eventually x := by
  cases a with
  | spent h _ => exact False.elim (Queue.silent (p:=target) h 0 f)
  | launch s i p =>
    obtain ⟨t,g⟩ := (alarm s).mpr ((outcome s).mp ⟨i,f⟩)
    have l : tick s i≤t := Nat.le_of_not_lt fun r => clear p _ (Nat.le_of_lt r) g
    refine ⟨t-tick s i,?_⟩
    rwa [reach,←run_add,Nat.add_sub_of_le l]

private theorem stutter (h : CTS.halted c) (q : ¬alarmBit.eventually x) :
    ∃ t,0<t ∧ Rel (CTS.next c) (run x t) ∧ ∀ j<t,¬alarmBit.fires (run x j) := by
  rw [show CTS.next c=c by rw [CTS.next,h]]
  refine ⟨1,by decide,Rel.spent h ?_,fun j _ f => q ⟨j,f⟩⟩
  rintro ⟨t,f⟩
  exact q ⟨1+t,by rwa [run_add]⟩

theorem advance (a : Rel c x) (f : ¬target.marked c) :
    ∃ t,0<t ∧ Rel (CTS.next c) (run x t) ∧ ∀ j<t,¬alarmBit.fires (run x j) := by
  cases a with
  | spent h q => exact stutter h q
  | launch s i p =>
    by_cases h : CTS.halted (current s i)
    · apply stutter h
      rintro ⟨t,g⟩
      have v : positive s=true := (alarm s).mp ⟨tick s i+t,by rwa [run_add]⟩
      have u : i≤command s := Nat.le_of_not_lt fun r => (p _ r).2 (skips s v).1
      exact active s v _ (Nat.lt_succ_of_le u) h
    have b : Path s (i+1) := by
      intro j l
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ l) with r|rfl
      · exact p j r
      exact ⟨h,f⟩
    have u : tick s i<tick s (i+1) :=
      Binary.earlier (loaded s) (w:=tape s) rfl (fun j l => (b j l).1)
          (by omega : i<i+1)
    refine ⟨tick s (i+1)-tick s i,by omega,?_,?_⟩
    · rw [reach,←run_add,Nat.add_sub_of_le (by omega),current,←successor]
      exact Rel.launch s (i+1) b
    intro j l
    rw [reach,←run_add]
    exact clear b _ (by omega)

def simulation : Simulation (@CTS.next program) target.marked alarmBit where
  Rel := Rel
  finish := finish
  advance := advance

theorem initial (s : Case) : simulation.Rel (source s) (start s) := by
  have u : reach s 0=start s := by
    rw [reach,tick,atAge,Binary.elapsed,show Flare.Focus.Path.state program (tape s) 0=
      CTS.initial program (tape s) by rfl];simp [CTS.initial,run]
  rw [←u]
  exact Rel.launch s 0 (by intro _ l;omega)

theorem initialized (w : Word) (l : w.length≤3) :
    simulation.Rel (CTS.initial program w) (code.row w) := by
  obtain ⟨s,rfl⟩ := all w l
  rw [placed]
  exact initial s

theorem correct (w : Word) (l : w.length≤3) :
    Halts CTS.next target.marked (CTS.initial program w) ↔ alarmBit.eventually (code.row w) :=
  simulation.correct (initialized w l)

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Spindle
