import Rule30.WatchHeadCanalDilationCode

/-! A raw Queue simulation at any fixed period per input, with no
global budget hypothesis. The detector stays dark through every
step on the way to the first mark and indefinitely on open runs. -/
namespace Rule30.SparseTag.Square.Dilation
open Rotor.Front.Pair.Compass.Queue.Flare
open Rotor.Front.Pair.Compass.Queue (silent launch)
open Rotor.Front.Pair.Compass.Queue.Fast (Clock)
open Pivot (domain)
open Focus.Path (state)

def tick (w : Bits) (c : Clock) (i : Nat) := c.P*Focus.Path.elapsed program w i
def reached (w : Bits) (c : Clock) (i : Nat) := run c.x (tick w c i)

structure Trace (detector : Detector) (w : Bits) (c : Clock) : Prop where
  loaded : c.Loaded program
  entry : c.E=launch 0 w
  steady : ∀ i,Couple.Path target w i → ¬CTS.halted (state program w i)
  clear : ∀{i},Couple.Path target w i → ∀ t<tick w c i,¬detector.fires (run c.x t)
  sound : detector.eventually c.x ↔ Reaches (CTS.initial program w)

variable {detector : Detector}

inductive Rel (detector : Detector) : State → Row → Prop where
  | launch (w : Bits) (c : Clock) (i : Nat) (a : Trace detector w c) (h : Couple.Path target w i) :
      Rel detector (state program w i) (reached w c i)

variable {s : State} {x : Row}

theorem finish (h : Rel detector s x) (e : Mark s) : detector.eventually x := by
  cases h with
  | launch w c i a p =>
    obtain ⟨t,f⟩ := a.sound.mpr ⟨i,e⟩
    have l : tick w c i≤t := Nat.le_of_not_lt fun r => a.clear p t r f
    refine ⟨t-tick w c i,?_⟩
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
    have u : tick w c i<tick w c (i+1) :=
      Nat.mul_lt_mul_of_pos_left
        (Focus.Path.earlier a.loaded a.entry b.live (by omega : i<i+1))
        c.positive
    refine ⟨tick w c (i+1)-tick w c i,by omega,?_,?_⟩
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
    change run c.x (c.P*Focus.Path.elapsed program w 0)=c.x
    simp [Focus.Path.elapsed,state,iterateSource,CTS.initial,run]
  rw [←z]
  exact Rel.launch w c 0 a (by intro _ l;omega)

set_option maxRecDepth 4500
variable (n : Nat) (xs w : Bits) (p : domain n w)
include p

theorem trace : Trace Prefix.alarm (raw xs w) (clock n xs w) := by
  refine ⟨loaded ..,initialRank ..,steady n xs w p,?_,?_⟩
  · intro i a t l
    rw [actual]
    by_cases e : w=intact n
    · subst w
      have b : i≤command n xs := Nat.le_of_not_lt fun h => (a _ h).2 (marked n xs)
      have g : tick (raw xs (intact n)) (clock n xs (intact n)) i≤contact n xs := by
        rw [tick,period,contact,epoch]
        apply Nat.mul_le_mul_left
        rcases Nat.lt_or_eq_of_le b with d|rfl
        · exact Nat.le_of_lt (Focus.Path.earlier (loaded n xs _) (initialRank n xs _) (path n xs).live d)
        exact Nat.le_refl _
      have := afterContact n xs
      have := lossTime n xs
      have := duration n xs
      rw [Prefix.fires]
      exact (firstAlarm n xs).2 _ (by unfold Cable.Oscillator.delay at *;omega)
    exact fun f => e ((spatial n xs w p).mp ⟨_,f⟩)
  rw [actual,spatial n xs w p,source n xs w p]

theorem initialized :
    (simulation Prefix.alarm).Rel (CTS.initial program (raw xs w)) ((code xs.length).row (raw xs w)) := by
  rw [installed n xs w p,←actual n xs w]
  exact (trace n xs w p).initial

end Rule30.SparseTag.Square.Dilation
