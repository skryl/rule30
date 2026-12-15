import Rule30.ForwardLoomPocketRun

/-! A launch-by-launch simulation with an absolute spatial alarm.
This includes the complete infinite runs of the two live inputs. -/
namespace Rule30.ForwardLoom.Spark.Pocket
open Rotor.Front.Pair.Compass.Queue
open Rotor.Front.Pair.Compass.Queue.Flare
open Fast (Clock Top)
open Rotor.Front.Pair.Compass.Pulse (Word)
open Watched.Control.Motion.Vault.Ray (walk)
open Two.Feedback.Five.Watch
open SparseTag.Tide hiding walk
open Column.Heartbeat (pulse lost breaks)
set_option maxRecDepth 4000
open Focus.Path (live state)

theorem safe {a b : Bool} {i t : Nat} (h : live program [a,b] i)
    (l : t<stamp a b i) : ¬Window.alarm.fires (run (board a b) t) := by
  intro f
  have r := (result a b).mp ((fixed a b).mp ⟨t,f⟩)
  subst b
  have e : i≤stop a := Nat.le_of_not_lt fun v => h _ v (emptyAt a)
  have v : t<duration a := by
    rw [←terminal]
    rcases Nat.eq_or_lt_of_le e with rfl|p
    · exact l
    exact Nat.lt_trans l (increasing _ _ (before a false) p)
  exact (report a false).1.quiet t (by unfold Window.date;omega) f

inductive Corresponds : CTS.Config program → Row → Prop where
  | atLaunch (a b : Bool) (i : Nat) (h : live program [a,b] i) :
    Corresponds (machine a b i) (run (board a b) (stamp a b i))

def execution : Simulation (@CTS.next program) (@CTS.halted program) Window.alarm where
  Rel := Corresponds
  finish := by
    rintro _ _ ⟨a,b,i,h⟩ z
    obtain ⟨t,g⟩ := (fixed a b).mpr ⟨i,z⟩
    have v : stamp a b i≤t := Nat.le_of_not_lt fun l => safe h l g
    exact ⟨t-stamp a b i,by rwa [←run_add,Nat.add_sub_of_le v]⟩

  advance := by
    rintro _ _ ⟨a,b,i,h⟩ z
    have d : live program [a,b] (i+1) := by
      intro k l
      rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ l) with rfl|p
      · exact z
      exact h k p
    have v := increasing _ _ d (by omega : i<i+1)
    refine ⟨stamp a b (i+1)-stamp a b i,by omega,?_,?_⟩
    · rw [←run_add,Nat.add_sub_of_le (Nat.le_of_lt v),machine,←Focus.Path.successor]
      exact .atLaunch a b (i+1) d
    intro k l
    rw [←run_add]
    exact safe d (by omega)

theorem initialized (a b : Bool) :
    execution.Rel (CTS.initial program [a,b]) (board a b) := by
  have h := Corresponds.atLaunch a b 0 (fun i e => by omega)
  have z : stamp a b 0=0 := by simp [stamp,Focus.Path.elapsed,state,iterateSource,CTS.initial]
  rw [z,run] at h
  exact h

end Rule30.ForwardLoom.Spark.Pocket
