import Rule30.WatchHeadCanalOscillatorReport

/-! Genuine positive-duration moves along the raw Queue launches.
An alarm can occur after the mark, never on the way to it. -/
namespace Rule30.SparseTag.Tide.Beat
open Rotor.Front.Pair.Compass.Queue.Flare
open Rotor.Front.Pair.Compass.Queue (silent launch)
open Rotor.Front.Pair.Compass.Queue.Fast (Clock)
open Record (stamp reached)
open Focus.Path (state)

structure Trace (detector : Detector) (w : Bits) (c : Clock) : Prop where
  loaded : c.Loaded program
  entry : c.E=launch 0 w
  phase : c.P=(Focus.Path.seed program).P
  steady : ∀ i,Couple.Path target w i → ¬CTS.halted (state program w i)
  quiet : ∀ t≤Duel.budget w.length,¬detector.fires (run c.x t)
  sound : detector.eventually c.x ↔ Reaches (CTS.initial program w)

variable {detector : Detector}

inductive Rel (detector : Detector) : State → Row → Prop where
  | launch (w : Bits) (c : Clock) (i : Nat) (a : Trace detector w c) (h : Couple.Path target w i) :
      Rel detector (state program w i) (reached w c i)

namespace Trace
variable {w : Bits} {c : Clock} {i : Nat}

theorem time (a : Trace detector w c) (k : Nat) :
    stamp w k=c.P*Focus.Path.elapsed program w k := by
  rw [a.phase];rfl

theorem clear (a : Trace detector w c) (h : Couple.Path target w i) :
    ∀ t<stamp w i,¬detector.fires (run c.x t) := by
  intro t g f
  obtain ⟨j,l,e⟩ := (due _).mp (a.sound.mp ⟨_,f⟩)
  have u : i≤j := Nat.le_of_not_lt (fun r => (h j r).2 e)
  have v : stamp w i≤Duel.budget w.length :=
    Couple.bounded target w i (deadline w.length+3) (by omega)
  exact a.quiet t (by omega) f

end Trace

variable {s : State} {x : Row}

theorem finish (h : Rel detector s x) (e : Mark s) : detector.eventually x := by
  cases h with
  | launch w c i a p =>
    obtain ⟨t,f⟩ := a.sound.mpr ⟨i,e⟩
    have l : stamp w i≤t := Nat.le_of_not_lt fun r => a.clear p t r f
    refine ⟨t-stamp w i,?_⟩
    rwa [reached,←run_add,Nat.add_sub_of_le l]

theorem advance (h : Rel detector s x) (e : ¬Mark s) :
    ∃ t,0<t ∧ Rel detector (CTS.next s) (run x t) ∧ ∀ j<t,¬detector.fires (run x j) := by
  cases h with
  | launch w c i a p =>
    have b : Couple.Path target w (i+1) := by
      intro j l
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ l) with d|rfl
      · exact p j d
      exact ⟨a.steady _ p,e⟩
    have u : stamp w i<stamp w (i+1) :=
      Nat.mul_lt_mul_of_pos_left
        (Focus.Path.earlier a.loaded a.entry b.live (by omega : i<i+1))
        (Focus.Path.seed program).positive
    refine ⟨stamp w (i+1)-stamp w i,by omega,?_,?_⟩
    · rw [reached,←run_add,Nat.add_sub_of_le (by omega),←Focus.Path.successor]
      exact Rel.launch w c (i+1) a b
    intro j l
    rw [reached,←run_add]
    exact a.clear b _ (by omega)

def simulation (detector : Detector) : Simulation (@CTS.next program) target.marked detector where
  Rel := Rel detector
  finish := finish
  advance := advance

theorem Trace.initial {w : Bits} {c : Clock} (a : Trace detector w c) :
    (simulation detector).Rel (CTS.initial program w) c.x := by
  have z : reached w c 0=c.x := by
    change run c.x ((Focus.Path.seed program).P*Focus.Path.elapsed program w 0)=c.x
    simp [Focus.Path.elapsed,state,iterateSource,CTS.initial,run]
  rw [←z]
  exact Rel.launch w c 0 a (by intro _ l;omega)

set_option maxRecDepth 4500
variable (B : Nat) (xs : Bits) (n : Nat) (b : Bool) (a : size xs.length n≤B)
include a

theorem trace : Trace Prefix.alarm (raw xs n b) (clock B xs n b a) := by
  refine ⟨loaded ..,rfl,rfl,steady xs n b,?_,actualAlarm B xs n b a⟩
  intro t h
  rw [actual]
  rw [length] at h
  apply quiet B xs n b a
  have := monotone a
  unfold missTime Cable.Oscillator.delay tempo
  omega

theorem initialized :
    (simulation Prefix.alarm).Rel (CTS.initial program (raw xs n b)) ((code B).row (raw xs n b)) := by
  rw [encoded B xs n b a,←actual B xs n b a]
  exact (trace B xs n b a).initial

end Rule30.SparseTag.Tide.Beat
