import Rule30.CompassQueueFlareRetryUnique

/-! A single-valued simulation with a fixed detector. Launches
through the first marked command use the moving Queue durations
on each of the four inputs. After exhaustion the source idles. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Retry
open Focus.Path (state)
open Prefix (alarm)
open CTS (initial next)

inductive Rel : CTS.Config program → Row → Prop where
  | start (n : Nat) (a b : Bool) :
      Rel (initial program (input a b)) (board n a b)
  | write (n : Nat) (b : Bool) :
      Rel (state program (input false b) 1) (run (board n false b) 6)
  | generated (n : Nat) :
      Rel (state program (input false true) 2) (run (board n false true) 790)
  | empty (n t : Nat) (h : 54≤t) :
      Rel (state program (input false false) 2) (run (board n false false) t)

def indexAt (t : Nat) := if t=0 then 0 else if t=6 then 1 else 2

variable {s d : CTS.Config program} {x : Row}

theorem presentation (h : Rel s x) :
    ∃ n a b t,s=state program (input a b) (indexAt t) ∧ x=run (board n a b) t := by
  cases h with
  | start n a b => exact ⟨n,a,b,0,rfl,rfl⟩
  | write n b => exact ⟨n,false,b,6,rfl,rfl⟩
  | generated n => exact ⟨n,false,true,790,rfl,rfl⟩
  | empty n t l =>
    have e : indexAt t=2 := by simp [indexAt,show t≠0 by omega,show t≠6 by omega]
    exact ⟨n,false,false,t,by rw [e],rfl⟩

theorem finish (h : Rel s x) (e : target.marked s) : alarm.eventually x := by
  cases h with
  | start n a b =>
    have q := (marks a b 0).mp e
    exact (verdict n a b).mpr (by simp_all)
  | write n b => have q := (marks false b 1).mp e;simp at q
  | generated n =>
    refine ⟨3661+26*n,?_⟩
    rw [←run_add,show 790+(3661+26*n)=4451+26*n by omega,Prefix.fires]
    exact (later n).1
  | empty n t l => have q := (marks false false 2).mp e;simp at q

theorem clear (n : Nat) (b : Bool) (j : Nat) (l : j<790) :
    ¬alarm.fires (run (board n false b) j) := by
  rw [Prefix.fires]
  cases b
  · exact fun h => negative n ⟨j,h⟩
  exact (later n).2 _ (by omega)

theorem advance (h : Rel s x) (e : ¬target.marked s) :
    ∃ t,0<t ∧ Rel (next s) (run x t) ∧ ∀ j<t,¬alarm.fires (run x j) := by
  cases h with
  | start n a b =>
    cases a
    · exact ⟨6,by decide,Rel.write n b,fun j l => clear n b j (by omega)⟩
    exact False.elim (e ((marks true b 0).mpr (by simp)))
  | write n b =>
    cases b
    · refine ⟨48,by decide,?_,?_⟩
      · rw [←run_add];exact Rel.empty n 54 (by decide)
      intro j l
      rw [←run_add]
      exact clear n false _ (by omega)
    refine ⟨784,by decide,?_,?_⟩
    · rw [←run_add];exact Rel.generated n
    intro j l
    rw [←run_add]
    exact clear n true _ (by omega)
  | generated n => exact False.elim (e ((marks false true 2).mpr (by simp)))
  | empty n t l =>
    refine ⟨1,by decide,?_,?_⟩
    · rw [←run_add];exact Rel.empty n _ (by omega)
    intro j _ u
    rw [←run_add,Prefix.fires] at u
    exact negative n ⟨_,u⟩

def simulation : Simulation (@next program) target.marked alarm where
  Rel := Rel
  finish := finish
  advance := advance

theorem initialized (n : Nat) (a b : Bool) :
    simulation.Rel (initial program (input a b)) ((code n).row (input a b)) := by
  rw [placed]
  exact Rel.start n a b

theorem single (h : simulation.Rel s x) (g : simulation.Rel d x) : s=d := by
  obtain ⟨n,a,b,t,rfl,u⟩ := presentation h
  obtain ⟨m,c,d,v,rfl,w⟩ := presentation g
  obtain ⟨rfl,rfl,rfl,rfl⟩ := unique (u.symm.trans w)
  rfl

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Retry
