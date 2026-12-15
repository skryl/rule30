import Rule30.CompassQueueFlareRetryRecover

/-! A single-valued simulation with a fixed detector. Launches
through the first marked command use the moving Queue durations
on each of the four inputs. After exhaustion the source idles. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Retry.Anchor.Duet
open Focus.Path (state)
open CTS (next)

inductive Rel : CTS.Config program → Row → Prop where
  | first (a b : Bool) :
      Rel (CTS.initial program (input a b)) (start a b)
  | write (b : Bool) :
      Rel (state program (input false b) 1) (run (start false b) 6)
  | generated :
      Rel (state program (input false true) 2) (run (start false true) 790)
  | empty (t : Nat) (h : 54≤t) :
      Rel (state program (input false false) 2) (run (start false false) t)

variable {s d : CTS.Config program} {x : Row}

theorem presentation (h : Rel s x) :
    ∃ a b t,s=state program (input a b) (indexAt t) ∧ x=run (start a b) t := by
  cases h with
  | first a b => exact ⟨a,b,0,rfl,rfl⟩
  | write b => exact ⟨false,b,6,rfl,rfl⟩
  | generated => exact ⟨false,true,790,rfl,rfl⟩
  | empty t l =>
    have e : indexAt t=2 := by simp [indexAt,show t≠0 by omega,show t≠6 by omega]
    exact ⟨false,false,t,by rw [e],rfl⟩

theorem finish (h : Rel s x) (e : target.marked s) : alarm.eventually x := by
  cases h with
  | first a b =>
    have q := (marks a b 0).mp e
    exact (eventual a b).mpr (by simp_all)
  | write b => have q := (marks false b 1).mp e;simp at q
  | generated =>
    refine ⟨2146,?_⟩
    rw [←run_add,show 790+(2146)=2936 by omega]
    exact (late false true).mpr rfl
  | empty t l => have q := (marks false false 2).mp e;simp at q

theorem clear (b : Bool) (j : Nat) (l : j<790) :
    ¬alarm.fires (run (start false b) j) := by
  rw [exact]
  simp [show j≠2936 by omega]

theorem advance (h : Rel s x) (e : ¬target.marked s) :
    ∃ t,0<t ∧ Rel (next s) (run x t) ∧ ∀ j<t,¬alarm.fires (run x j) := by
  cases h with
  | first a b =>
    cases a
    · exact ⟨6,by decide,Rel.write b,fun j l => clear b j (by omega)⟩
    exact False.elim (e ((marks true b 0).mpr (by simp)))
  | write b =>
    cases b
    · refine ⟨48,by decide,?_,?_⟩
      · rw [←run_add];exact Rel.empty 54 (by decide)
      intro j l
      rw [←run_add]
      exact clear false _ (by omega)
    refine ⟨784,by decide,?_,?_⟩
    · rw [←run_add];exact Rel.generated
    intro j l
    rw [←run_add]
    exact clear true _ (by omega)
  | generated => exact False.elim (e ((marks false true 2).mpr (by simp)))
  | empty t l =>
    refine ⟨1,by decide,?_,?_⟩
    · rw [←run_add];exact Rel.empty _ (by omega)
    intro j _ u
    rw [←run_add,exact] at u
    simp at u

def simulation : Simulation (@next program) target.marked alarm where
  Rel := Rel
  finish := finish
  advance := advance

theorem initialized (a b : Bool) :
    simulation.Rel (CTS.initial program (input a b)) (code.row (input a b)) := by
  rw [encoded]
  exact Rel.first a b

theorem single (h : simulation.Rel s x) (g : simulation.Rel d x) : s=d := by
  obtain ⟨a,b,t,rfl,u⟩ := presentation h
  obtain ⟨c,d,v,rfl,w⟩ := presentation g
  obtain ⟨rfl,rfl,rfl⟩ := unique (u.symm.trans w)
  rfl

theorem correct (a b : Bool) : Halts next target.marked (CTS.initial program (input a b)) ↔
    alarm.eventually (code.row (input a b)) := simulation.correct (initialized a b)

theorem noInput (t : Nat) : ¬alarm.fires (run (code.row []) t) := by
  have h : code.row []=code.row (input false false) := rfl
  rw [h,encoded,exact]
  simp

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Retry.Anchor.Duet
