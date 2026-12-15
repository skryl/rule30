import Rule30.CompassQueueFlareProbeObserve

/-! From a physical probe with first-hit timing to the full
positive-duration simulation contract for a cyclic mark. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.ProbePlan
open Pulse (Word)
open CTS (Config initial next halted)
open Focus.Path (state)
open Couple (Path stamp)
open Prefix (alarm)
open Plan (Target)

structure Protocol (p : Target) where
  pick : Word → ProbePlan p.prog
  result : ∀ w,
    (Halts next p.marked (CTS.initial p.prog w) → first ((code pick).row w) (pick w).signal) ∧
    (¬Halts next p.marked (CTS.initial p.prog w) → ¬rings ((code pick).row w))
  earlier : ∀ w, Halts next p.marked (CTS.initial p.prog w) →
    ∃ i, p.marked (state p.prog w i) ∧ Couple.stamp p w i<(pick w).signal

namespace Protocol
variable {p : Target} (s : Protocol p)

def reached (w : Word) (i : Nat) := run ((code s.pick).row w) (Couple.stamp p w i)

inductive Rel : Config p.prog → Row → Prop where
  | launch (w : Word) (i : Nat) (h : Path p w i) :
      Rel (state p.prog w i) (s.reached w i)
  | empty {c : Config p.prog} {x : Row} (a : halted c) (b : ¬alarm.eventually x) : Rel c x

theorem begins (w : Word) : s.Rel (CTS.initial p.prog w) ((code s.pick).row w) := by
  have a : s.reached w 0=(code s.pick).row w := by
    simp [reached,Couple.stamp,Focus.Path.elapsed,state,iterateSource,CTS.initial,run]
  rw [←a]
  exact Rel.launch w 0 (by intro _ l;omega)

theorem time {w : Word} {i : Nat} (a : Path p w i)
    (h : Halts next p.marked (CTS.initial p.prog w)) : Couple.stamp p w i<(s.pick w).signal := by
  obtain ⟨j,m,l⟩ := s.earlier w h
  rcases Nat.lt_trichotomy i j with g|rfl|g
  · have f : Focus.Path.live p.prog w j := by
      intro k hk z
      rw [state,show j=k+(j-k) by omega,Focus.Path.plus] at m
      exact Queue.silent (p:=p) z _ m
    apply Nat.lt_trans _ l
    exact Nat.mul_lt_mul_of_pos_left
      (Focus.Path.earlier ((s.pick w).loaded (Queue.launch 0 w)) rfl f g)
      (Focus.Path.seed p.prog).positive
  · exact l
  exact False.elim ((a j g).2 m)

theorem clear {w : Word} {i : Nat} (a : Path p w i) :
    ∀ t<Couple.stamp p w i,¬alarm.fires (run ((code s.pick).row w) t) := by
  intro t l g
  have f := (Prefix.fires _).mp g
  have h : Halts next p.marked (CTS.initial p.prog w) := Classical.byContradiction fun z => (s.result w).2 z ⟨t,f⟩
  exact ((s.result w).1 h).2 t (Nat.lt_trans l (s.time a h)) f

theorem finish {c : Config p.prog} {x : Row} (h : s.Rel c x) (g : p.marked c) :
    alarm.eventually x := by
  cases h with
  | empty u _ => exact False.elim (Queue.silent (p:=p) u 0 g)
  | launch w i a =>
    have z : Halts next p.marked (CTS.initial p.prog w) := ⟨i,g⟩
    refine ⟨(s.pick w).signal-Couple.stamp p w i,?_⟩
    rw [reached,←run_add,Nat.add_sub_of_le (Nat.le_of_lt (s.time a z)),Prefix.fires]
    exact ((s.result w).1 z).1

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
      rw [reached,←run_add,Prefix.fires] at e
      have r : Halts next p.marked (CTS.initial p.prog w) := Classical.byContradiction fun f => (s.result w).2 f ⟨_,e⟩
      obtain ⟨j,f⟩ := r
      by_cases u : j<i
      · exact (a j u).2 f
      rw [show j=i+(j-i) by omega,Focus.Path.plus] at f
      exact Queue.silent (p:=p) z _ f
    have b : Path p w (i+1) := by
      intro j l
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ l) with d|rfl
      · exact a j d
      exact ⟨z,g⟩
    have e : Couple.stamp p w i<Couple.stamp p w (i+1) :=
      Nat.mul_lt_mul_of_pos_left
        (Focus.Path.earlier ((s.pick w).loaded (Queue.launch 0 w)) rfl b.live (by omega : i<i+1))
        (Focus.Path.seed p.prog).positive
    refine ⟨Couple.stamp p w (i+1)-Couple.stamp p w i,by omega,?_,?_⟩
    · rw [reached,←run_add,Nat.add_sub_of_le (by omega),←Focus.Path.successor]
      exact Rel.launch w (i+1) b
    intro j l
    rw [reached,←run_add]
    exact s.clear b _ (by omega)

def simulation : Simulation (@next p.prog) p.marked alarm where
  Rel := s.Rel
  finish := s.finish
  advance := s.advance

end Protocol
end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.ProbePlan
