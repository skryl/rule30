import Rule30.CopperMinuetCost

/-! At command numbers divisible by four, a pair of highs twenty commands apart must straddle a round boundary. Both highs are genuine first-letter reads, and the round has precisely one letter. -/
namespace Rule30.Copper.Minuet
open DoubleRelay.Bobbin
open Rotor.Front.Pair.Compass
open Queue.Binary (age body parse elapsed Move)
open Queue.Fast (Clock shape)
open Queue.Flare.Focus.Path (state live plus successor)
open Queue.Tower.Sentry.Canal hiding extra
open Pulse (Word)
open Ruler (frame)
open Track.Latch.Pair (payload)
open GuardFork (Socket)
open Chant (program)
open Track (Lane Sym)
open Track.Mirror (X Y Letter extra)
open Track.Latch.Script (alphabet controller)
open Track.Latch.Silence (front_pick selected_at)
open Track (Triple High)

set_option Elab.async false
set_option maxRecDepth 6200

open Track.Latch (machine initial seed Emitter)
open Weave (start input)

private theorem aligned {w : Word} {i : Nat} (e : i%4=0) (h : (input w)[i]?=some true) :
    i%8=0 := by
  induction w generalizing i with
  | nil => simp [input] at h
  | cons b w ih =>
    rw [input,List.flatMap_cons,←input] at h
    have l : (Weave.letter b).length=8 := by cases b <;> rfl
    by_cases p : i<(Weave.letter b).length
    · rw [List.getElem?_append_left p] at h
      have f : ∀b (j : Fin (Weave.letter b).length),j.val%4=0 →
          (Weave.letter b)[j.val]?=some true → j.val%8=0 := by decide
      exact f b ⟨i,p⟩ e h
    rw [List.getElem?_append_right (by omega),l] at h
    have := ih (by omega) h
    omega

theorem offset {P : Word} {s : Weave.State} {i : Nat} (d : i<fee P s)
    (e : i%4=0) (h : High (start (machine P).compile s) i) :
    i%8=0 ∧ i+8≤8*s.2.length := by
  by_cases b : i<8*s.2.length
  · have u : i<(start (machine P).compile s).tape.length := by
      change i<(input s.2).length
      rwa [Weave.length]
    have a := aligned (w:=s.2) e ((Track.Timing.cut _ _ u).2.symm.trans h)
    omega
  let w := Weave.stream (machine P).compile s
  have k : i-8*s.2.length<(Weave.middle w).length := by
    change i<8*s.2.length+(Weave.middle w).length at d
    omega
  rw [High,show i=8*s.2.length+(i-8*s.2.length) by omega,Code.plus,Weave.middleAt] at h
  have t := (Track.Triple.second w).2 _ ((Track.Timing.cut
    (Weave.pivot (machine P).compile s.1 w) _ k).2.symm.trans h)
  omega

theorem crossing {P : Word} {s : Weave.State} {i : Nat} (d : i<fee P s)
    (e : i%4=0) (h : High (start (machine P).compile s) i)
    (k : High (start (machine P).compile s) (i+20)) : i=0 ∧ s.2=[false] := by
  obtain ⟨r,l⟩ := offset d e h
  have u : fee P s≤i+20 := by
    apply Nat.le_of_not_gt
    intro y
    have := (offset y (by omega) k).1
    omega
  have m := price P s
  have z : i=0 := by omega
  obtain ⟨b,a⟩ := List.length_eq_one_iff.mp (show s.2.length=1 by omega)
  refine ⟨z,?_⟩
  rcases s with ⟨p,w⟩
  change w=[b] at a
  subst w i
  cases b
  · rfl
  exact False.elim ((by decide : some false ≠ some true) h)

end Rule30.Copper.Minuet
