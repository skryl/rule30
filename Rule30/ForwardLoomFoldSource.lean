import Rule30.ForwardLoomFoldDrain

/-! Actual cyclic tag trajectories on the two promised regions. -/
namespace Rule30.ForwardLoom.Fold
open Rotor.Front.Pair.Compass.Queue.Flare.Focus.Path (state live plus)
open Spark.Source (group tape join cfg program Stops)
open Cadence (Flags pad)

variable (n : Nat) {b c : Nat} {s : Flags}

theorem loaded (h : Valid n b s) (l : c≤n) :
    state program (input n b c s) (span n b)=CTS.initial program (payload n b c) := by
  change Spark.Source.atStep (cfg 0 (pad s++tail n b c)) (span n b)=_
  rw [span,←h.length,Cadence.pass,produced n h l];rfl

theorem rest (h : Valid n b s) (l : c≤n) (d : Nat) :
    state program (input n b c s) (span n b+d)=state program (payload n b c) d := by
  rw [state,plus]
  exact congrArg (fun x => iterateSource CTS.next x d) (loaded n h l)

theorem safe (h : b≤n) (a : 3*c<b) :
    Spark.Source.Safe 0 (boundary n c) (residual n b c) := by
  unfold Spark.Source.Safe residual boundary;omega

theorem prior (h : Valid n b s) (l : c≤n) : live program (input n b c s) (span n b) := by
  intro d u
  apply Spark.Source.before
  change d<(input n b c s).length
  rw [lengthIn n h l]
  unfold span count at u;unfold size;omega

theorem permanent (h : Valid n b s) (a : 3*c<b) (d : Nat) :
    ¬CTS.halted (state program (input n b c s) d) := by
  have l : c≤n := by have := h.le;omega
  by_cases q : d<span n b
  · exact prior n h l d q
  rw [show d=span n b+(d-span n b) by omega,rest n h l]
  exact Spark.Source.infinite 0 _ _ _ (safe n h.le a)

theorem first (h : Valid n b s) (a : good n b c) :
    Stops (CTS.initial program (input n b c s)) (index n) := by
  have l := Nat.le_of_dvd (h.positive n) a.2.2
  have w := duration n h.pos h.le a
  constructor
  · change CTS.halted (state program (input n b c s) (index n))
    have m : span n b≤index n := by
      have := margin n (h.positive n);unfold size span count at *;omega
    rw [←Nat.add_sub_of_le m,rest n h l]
    exact w.1
  intro d u
  by_cases q : d<span n b
  · exact prior n h l d q
  change ¬CTS.halted (state program (input n b c s) d)
  rw [show d=span n b+(d-span n b) by omega,rest n h l]
  exact w.2 _ (by omega)

theorem earlier (h : Valid n b s) (l : legal n b c) : live program (input n b c s) (index n) := by
  rcases l with a|a
  · exact (first n h a).2
  exact fun d _ => permanent n h a d

theorem classification (h : Valid n b s) (l : legal n b c) :
    Spark.Source.stops (input n b c s) ↔ b≤c := by
  rcases l with a|a
  · exact iff_of_true ⟨_,(first n h a).1⟩ a.1
  exact iff_of_false (fun ⟨d,g⟩ => permanent n h a d g) (by omega)

end Rule30.ForwardLoom.Fold
