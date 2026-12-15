import Rule30.CompassQueueFlareBeaconWestRead

/-! Two simulations for the same input pair. The first detector
can fire at the exact launch tick. The second keeps running
through a positive-duration westward flight. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Beacon
open CTS (Config next halted)
open Focus.Path (elapsed state)
open Couple (Path)

variable (k : Nat)
def time (b : Bool) (i : Nat) := 2*elapsed (program k) (input b) i
def row (b : Bool) (i : Nat) := run (board k b) (time k b i)

theorem endTime : time k true 3=ticks k := by rw [time,duration,scheduled]

theorem last {i : Nat} (h : Path (target k) (input true) i) : i≤3 :=
  Nat.le_of_not_gt fun z => (h 3 z).2 ((qualifies k true).mpr rfl)

theorem bound {i : Nat} (h : Path (target k) (input true) i) : time k true i≤ticks k := by
  rw [←endTime]
  rcases Nat.lt_or_eq_of_le (last k h) with l|rfl
  · exact Nat.mul_le_mul_left _ (Nat.le_of_lt (Focus.Path.earlier
      (loaded k true) rfl (path k true).live l))
  exact Nat.le_refl _

theorem clean {b : Bool} {i : Nat} (h : Path (target k) (input b) i) (s : Nat)
    (l : s<time k b i) : ¬alarm.fires (run (board k b) s) := by
  cases b
  · exact silent k s
  exact before k true s (Nat.lt_of_lt_of_le l (bound k h))

inductive Rel : Config (program k) → Row → Prop where
  | command (b : Bool) (i : Nat) (h : Path (target k) (input b) i) :
      Rel (state (program k) (input b) i) (row k b i)
  | empty {c : Config (program k)} {x : Row} (u : halted c) (v : ¬alarm.eventually x) :
      Rel c x

theorem finish {c : Config (program k)} {x : Row} (h : Rel k c x) (g : (target k).marked c) :
    alarm.eventually x := by
  cases h with
  | empty u _ => exact False.elim (Queue.silent (p:=target k) u 0 g)
  | command b i h =>
    have z : b=true := (source k b).mp ⟨i,g⟩
    subst b
    have l : i=3 := Nat.le_antisymm (last k h)
      (Nat.le_of_not_gt (fun u => (path k true i u).2 g))
    rw [l,row,endTime]
    exact ⟨0,(contact k true).mpr rfl⟩

private theorem rest {c : Config (program k)} {x : Row} (a : halted c) (v : ¬alarm.eventually x) :
    ∃ t,0<t ∧ Rel k (next c) (run x t) ∧ ∀ j<t,¬alarm.fires (run x j) := by
  rw [show next c=c by rw [next,a]]
  exact ⟨1,by decide,Rel.empty a (fun ⟨s,h⟩ => v ⟨1+s,by rw [run_add];exact h⟩),
    fun i _ h => v ⟨i,h⟩⟩

theorem advance {c : Config (program k)} {x : Row} (h : Rel k c x) (g : ¬(target k).marked c) :
    ∃ t,0<t ∧ Rel k (next c) (run x t) ∧ ∀ j<t,¬alarm.fires (run x j) := by
  cases h with
  | empty u v => exact rest k u v
  | command b i h =>
    by_cases u : halted (state (program k) (input b) i)
    · apply rest k u
      rintro ⟨t,e⟩
      rw [row,←run_add] at e
      have v := (verdict k b).mp ⟨_,e⟩
      subst b
      rcases Nat.lt_or_eq_of_le (last k h) with l|rfl
      · exact (path k true i l).1 u
      exact g ((qualifies k true).mpr rfl)
    have a : Path (target k) (input b) (i+1) := by
      intro j l
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ l) with r|rfl
      · exact h j r
      exact ⟨u,g⟩
    have z : time k b i<time k b (i+1) :=
      Nat.mul_lt_mul_of_pos_left (Focus.Path.earlier (loaded k b) rfl a.live
        (by omega : i<i+1)) (by decide)
    refine ⟨time k b (i+1)-time k b i,by omega,?_,?_⟩
    · rw [row,←run_add,Nat.add_sub_of_le (by omega),←Focus.Path.successor]
      exact Rel.command b _ a
    intro j l
    rw [row,←run_add]
    exact clean k a _ (by omega)

def simulation : Simulation (@next (program k)) (target k).marked alarm where
  Rel := Rel k
  finish := finish k
  advance := advance k

theorem init (b : Bool) :
    (simulation k).Rel (CTS.initial (program k) (input b)) (board k b) := by
  have h := Rel.command (k:=k) b 0 (by intro _ l;omega)
  simpa [row,time,elapsed,state,iterateSource,CTS.initial,run] using h

namespace West
variable (m : Nat) (b : Bool)

def answer : Couple.Answer (target k) where
  w := input b
  clock := reader k m b
  loaded := loaded k m b
  launched := rfl
  sound h := ((reader k m b).rawObserver (p:=target k) (loaded k m b) (w:=input b) rfl).mp
    ((source k b).mpr ((verdict k m b).mp h))
  answer h := by
    have e := (source k b).mp (((reader k m b).rawObserver (p:=target k)
      (loaded k m b) (w:=input b) rfl).mpr h)
    subst b
    refine ⟨3,finish k m,?_,?_,positive k m⟩
    · exact ((reader k m true).rawMarkedStep (p:=target k) (loaded k m true)
        ((reader k m true).start (w:=input true) rfl) 3).mp ((qualifies k true).mpr rfl)
    change time k true 3<finish k m
    rw [endTime,finish];omega

theorem init : (Couple.Answer.simulation (target k)).Rel
    (CTS.initial (program k) (input b)) (launchRow k m b) :=
  (answer k m b).initRel

end West
end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Beacon
