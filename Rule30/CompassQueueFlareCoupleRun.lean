import Rule30.CompassQueueFlareCoupleDelay

/-! A positive-duration simulation step for every actual moving
Queue command. An empty tape remains an unmarked, absorbing state. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Couple
open Pulse (Word)
open CTS (Config initial next halted)
open Focus.Path (state elapsed live)
open Plan (Target)
open Prefix (alarm)

def Path (p : Target) (w : Word) (i : Nat) :=
  ∀ j<i,¬halted (state p.prog w j) ∧ ¬p.marked (state p.prog w j)

theorem Path.live {p : Target} {w : Word} {i : Nat} (h : Path p w i) : live p.prog w i :=
  fun j l => (h j l).1

namespace Scheme
variable {p : Target} (s : Scheme p)

def reached (w : Word) (i : Nat) := run (s.code.row w) (stamp p w i)

inductive Rel : Config p.prog → Row → Prop where
  | launch (w : Word) (i : Nat) (h : Path p w i) :
      Rel (state p.prog w i) (s.reached w i)
  | empty {c : Config p.prog} {x : Row} (a : halted c) (b : ¬alarm.eventually x) : Rel c x

theorem initRel (w : Word) : s.Rel (initial p.prog w) (s.code.row w) := by
  have a : s.reached w 0=s.code.row w := by
    simp [reached,stamp,elapsed,state,iterateSource,initial,run]
  rw [←a]
  exact Rel.launch w 0 (by intro _ l;omega)

theorem beforeData {w : Word} {i : Nat} (a : Path p w i)
    (h : Halts next p.marked (initial p.prog w)) :
    stamp p w i<s.startData w.length ∧ s.startData w.length<s.message w := by
  obtain ⟨j,l,g⟩ := s.byBound w h
  have e : i≤j := Nat.le_of_not_gt (fun z => (a j z).2 g)
  exact s.delay w i (by omega)

theorem clear {w : Word} {i : Nat} (a : Path p w i) :
    ∀ t<stamp p w i,¬alarm.fires (run (s.code.row w) t) := by
  intro t l g
  have h := (s.detected w).mpr ⟨t,g⟩
  obtain ⟨u,v⟩ := s.beforeData a h
  exact (s.earliest w h).2 t (by omega) ((Prefix.fires _).mp g)

theorem finish {c : Config p.prog} {x : Row} (h : s.Rel c x) (g : p.marked c) :
    alarm.eventually x := by
  cases h with
  | empty u _ => exact False.elim (Queue.silent (p:=p) u 0 g)
  | launch w i a =>
    have z : Halts next p.marked (initial p.prog w) := ⟨i,g⟩
    obtain ⟨u,v⟩ := s.beforeData a z
    refine ⟨s.message w-stamp p w i,?_⟩
    rw [reached,←run_add,Nat.add_sub_of_le (by omega),Prefix.fires]
    exact (s.earliest w z).1

theorem rest {c : Config p.prog} {x : Row} (a : halted c) (b : ¬alarm.eventually x) :
    ∃ t,0<t ∧ s.Rel (next c) (run x t) ∧ ∀ j<t,¬alarm.fires (run x j) := by
  rw [show next c=c by rw [next,a]]
  exact ⟨1,by decide,Rel.empty a (fun ⟨k,e⟩ => b ⟨1+k,by rw [run_add];exact e⟩),
    fun j _ g => b ⟨j,g⟩⟩

theorem advance {c : Config p.prog} {x : Row} (h : s.Rel c x) (g : ¬p.marked c) :
    ∃ t,0<t ∧ s.Rel (next c) (run x t) ∧ ∀ j<t,¬alarm.fires (run x j) := by
  cases h with
  | empty a b => exact s.rest a b
  | launch w i a =>
    by_cases z : halted (state p.prog w i)
    · apply s.rest z
      rintro ⟨t,e⟩
      rw [reached,←run_add] at e
      obtain ⟨j,f⟩ := (s.detected w).mpr ⟨_,e⟩
      by_cases u : j<i
      · exact (a j u).2 f
      rw [show j=i+(j-i) by omega,Focus.Path.plus] at f
      exact Queue.silent (p:=p) z _ f
    have b : Path p w (i+1) := by
      intro j l
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ l) with d|rfl
      · exact a j d
      exact ⟨z,g⟩
    have e : stamp p w i<stamp p w (i+1) :=
      Nat.mul_lt_mul_of_pos_left (Focus.Path.earlier (s.loaded w) (s.launched w) b.live
        (by omega : i<i+1)) (Focus.Path.seed p.prog).positive
    refine ⟨stamp p w (i+1)-stamp p w i,by omega,?_,?_⟩
    · rw [reached,←run_add,Nat.add_sub_of_le (by omega),←Focus.Path.successor]
      exact Rel.launch w (i+1) b
    intro j l
    rw [reached,←run_add]
    exact s.clear b _ (by omega)

def simulation : Simulation (@next p.prog) p.marked alarm where
  Rel := s.Rel
  finish := s.finish
  advance := s.advance

theorem correct (w : Word) :
    Halts next p.marked (initial p.prog w) ↔ alarm.eventually (s.code.row w) :=
  s.simulation.correct (s.initRel w)

end Scheme
end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Couple
