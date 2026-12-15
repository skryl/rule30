import Rule30.ForwardLoomSparkShortVeto

/-! The same tag moves with the Watch three-cell alarm. No size
cutoff is imposed on the sequence of source steps for live inputs. -/
namespace Rule30.ForwardLoom.Spark.Source.Short
open Rotor.Front.Pair.Compass.Queue.Flare
open Rotor.Front.Pair.Compass.Pulse (Word)
open Rotor.Front.Pair.Compass.Queue (launch)
open Column.Heartbeat (pulse breaks lost)
open Two.Feedback.Five.Watch
open SparseTag.Tide (Near.trim Near.slide Near.due Near.saved)
open SparseTag.Tide
open Focus.Path (state live)
set_option maxRecDepth 5000

variable {n j i : Nat}

theorem safe (l : j≤n+1) (a : live program (input n j) i) {t : Nat}
    (b : t<stamp n (input n j) i) :
    ¬Window.alarm.fires (run (device.row (input n j)) t) := by
  intro f
  have u := (pin n l).mp ((reportAt n l).1.ever.mp ⟨_,f⟩)
  subst j
  have m : i≤index n := Nat.le_of_not_lt fun e => a _ e (terminal n)
  have v : t<ticks n := by
    rw [←terminalStamp]
    rcases Nat.eq_or_lt_of_le m with rfl|e
    · exact b
    exact Nat.lt_trans b (increasing n (earlier n l) e)
  exact (reportAt n l).1.quiet t (by unfold Window.date;omega) f

inductive Corresponds : State → Row → Prop where
  | atLaunch (n j i : Nat) (l : j≤n+1) (a : live program (input n j) i) :
    Corresponds (state program (input n j) i)
      (run (device.row (input n j)) (stamp n (input n j) i))

def execution : Simulation (@CTS.next program) (@CTS.halted program) Window.alarm where
  Rel := Corresponds
  finish := by
    rintro _ _ ⟨n,j,i,l,a⟩ z
    obtain ⟨t,g⟩ := (fixed n l).mpr ⟨i,z⟩
    have v : stamp n (input n j) i≤t := Nat.le_of_not_lt fun b => safe l a b g

    exact ⟨t-stamp n (input n j) i,by rwa [←run_add,Nat.add_sub_of_le v]⟩
  advance := by
    rintro _ _ ⟨n,j,i,l,a⟩ z
    have d : live program (input n j) (i+1) := by
      intro k h
      rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ h) with rfl|b
      · exact z
      exact a k b
    have v := increasing n d (by omega : i<i+1)
    refine ⟨stamp n (input n j) (i+1)-stamp n (input n j) i,by omega,?_,?_⟩
    · rw [←run_add,Nat.add_sub_of_le (Nat.le_of_lt v),←Focus.Path.successor]
      exact .atLaunch n j (i+1) l d
    intro k h
    rw [←run_add]
    exact safe l d (by omega)

theorem initialized (l : j≤n+1) :
    execution.Rel (CTS.initial program (input n j)) (device.row (input n j)) := by
  have h := Corresponds.atLaunch n j 0 l (fun i e => by omega)
  have z : stamp n (input n j) 0=0 := by
    simp [stamp,Focus.Path.elapsed,state,iterateSource,CTS.initial]
  rw [z,run] at h
  exact h

end Rule30.ForwardLoom.Spark.Source.Short
