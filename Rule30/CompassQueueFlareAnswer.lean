import Rule30.CompassQueueFlareCoupleRun

/-! A local contract for any loaded Queue clock on a single
starting row. The same clock must read the mark, run every
transition and provide its duration. The physical test fires
strictly after some marked reading, or stays dark forever. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Couple
open Pulse (Word)
open CTS (Config initial next halted)
open Focus.Path (state elapsed)
open Fast (Clock shape)
open Plan (Target)
open Prefix (alarm)

structure Answer (p : Target) where
  w : Word
  clock : Clock
  loaded : clock.Loaded p.prog
  launched : clock.E=launch 0 w
  sound : alarm.eventually clock.x →
    ∃ i, clock.RawReport (shape p.prog) p.mark.val i 0
  answer : (∃ i, clock.RawReport (shape p.prog) p.mark.val i 0) →
    ∃ i t, clock.RawReport (shape p.prog) p.mark.val i 0 ∧
      clock.P*elapsed p.prog w i<t ∧ first clock.x t

namespace Answer
variable {p : Target} (s : Answer p)

def tick (i : Nat) := s.clock.P*elapsed p.prog s.w i
def reached (i : Nat) := run s.clock.x (s.tick i)

theorem seen (i : Nat) : p.marked (state p.prog s.w i) ↔
    s.clock.RawReport (shape p.prog) p.mark.val i 0 :=
  s.clock.rawMarkedStep s.loaded (s.clock.start s.launched) i

theorem bound {i : Nat} (a : Path p s.w i)
    (h : ∃ j,s.clock.RawReport (shape p.prog) p.mark.val j 0) :
    ∃ t, s.tick i<t ∧ first s.clock.x t := by
  obtain ⟨j,t,r,g,u⟩ := s.answer h
  have m := (s.seen j).mpr r
  refine ⟨t,?_,u⟩
  rcases Nat.lt_trichotomy i j with l|rfl|l
  · have v : Focus.Path.live p.prog s.w j := by
      intro k hk z
      rw [state,show j=k+(j-k) by omega,Focus.Path.plus] at m
      exact Queue.silent (p:=p) z _ m
    exact Nat.lt_trans (Nat.mul_lt_mul_of_pos_left
      (Focus.Path.earlier s.loaded s.launched v l) s.clock.positive) g
  · exact g
  exact False.elim ((a j l).2 m)

theorem clear {i : Nat} (a : Path p s.w i) :
    ∀ t<s.tick i,¬alarm.fires (run s.clock.x t) := by
  intro t l g
  obtain ⟨k,u,v⟩ := s.bound a (s.sound ⟨t,g⟩)
  exact v.2 t (by omega) ((Prefix.fires _).mp g)

inductive Rel (p : Target) : Config p.prog → Row → Prop where
  | launch (r : Answer p) (i : Nat) (h : Path p r.w i) :
      Rel p (state p.prog r.w i) (r.reached i)
  | empty {c : Config p.prog} {x : Row} (a : halted c) (b : ¬alarm.eventually x) : Rel p c x

theorem initRel : Rel p (initial p.prog s.w) s.clock.x := by
  have a : s.reached 0=s.clock.x := by
    simp [reached,tick,elapsed,state,iterateSource,initial,run]
  rw [←a]
  exact Rel.launch s 0 (by intro _ l;omega)

theorem finish {c : Config p.prog} {x : Row} (h : Rel p c x) (g : p.marked c) :
    alarm.eventually x := by
  cases h with
  | empty u _ => exact False.elim (Queue.silent (p:=p) u 0 g)
  | launch s i a =>
    obtain ⟨t,l,u⟩ := s.bound a ⟨i,(s.seen i).mp g⟩
    refine ⟨t-s.tick i,?_⟩
    rw [reached,←run_add,Nat.add_sub_of_le (Nat.le_of_lt l),Prefix.fires]
    exact u.1

theorem rest {c : Config p.prog} {x : Row} (a : halted c) (b : ¬alarm.eventually x) :
    ∃ t,0<t ∧ Rel p (next c) (run x t) ∧ ∀ j<t,¬alarm.fires (run x j) := by
  rw [show next c=c by rw [next,a]]
  exact ⟨1,by decide,Rel.empty a (fun ⟨k,e⟩ => b ⟨1+k,by rw [run_add];exact e⟩),
    fun j _ g => b ⟨j,g⟩⟩

theorem advance {c : Config p.prog} {x : Row} (h : Rel p c x) (g : ¬p.marked c) :
    ∃ t,0<t ∧ Rel p (next c) (run x t) ∧ ∀ j<t,¬alarm.fires (run x j) := by
  cases h with
  | empty a b => exact rest a b
  | launch s i a =>
    by_cases z : halted (state p.prog s.w i)
    · apply rest z
      rintro ⟨t,e⟩
      rw [reached,←run_add] at e
      obtain ⟨j,u⟩ := s.sound ⟨_,e⟩
      have f := (s.seen j).mpr u
      by_cases u : j<i
      · exact (a j u).2 f
      rw [state,show j=i+(j-i) by omega,Focus.Path.plus] at f
      exact Queue.silent (p:=p) z _ f
    have b : Path p s.w (i+1) := by
      intro j l
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ l) with d|rfl
      · exact a j d
      exact ⟨z,g⟩
    have e : s.tick i<s.tick (i+1) :=
      Nat.mul_lt_mul_of_pos_left (Focus.Path.earlier s.loaded s.launched b.live
        (by omega : i<i+1)) s.clock.positive
    refine ⟨s.tick (i+1)-s.tick i,by omega,?_,?_⟩
    · rw [reached,←run_add,Nat.add_sub_of_le (by omega),←Focus.Path.successor]
      exact Rel.launch s (i+1) b
    intro j l
    rw [reached,←run_add]
    exact s.clear b _ (by omega)

def simulation (p : Target) : Simulation (@next p.prog) p.marked alarm where
  Rel := Rel p
  finish := finish
  advance := advance

theorem correct : Halts next p.marked (initial p.prog s.w) ↔ alarm.eventually s.clock.x :=
  (simulation p).correct s.initRel

end Answer
end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Couple
