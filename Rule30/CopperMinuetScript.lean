import Rule30.CopperMinuetGrid

/-! The same calendar works for every finite two-counter program interpreted by the fixed eight-phase Script table. Both external readers permit unbounded erasure of whole tests. -/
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

open Track.Latch (Emitter initial seed read)
open Track.Latch.Clock (trace)
open Track.Latch.Bell (Tuned)

def Double (f : Nat → Bool) (k : Nat) :=
  f (20*k)=true ∧ f (20*(k+1))=true

structure Response (P v : Word) (H : Prop) : Prop where
  exactHead : ∀retry k,Double (read P v retry) k ↔ Half P v (20*k)
  exactTime : ∀launch j,PulsePair (trace P v launch) j ↔ Half P v j
  calendar : ∀j,Half P v j → j%20=0
  permanent : H → ∃N,∀launch j,N≤j → (PulsePair (trace P v launch) j ↔ j%20=0)
  retained : ∀retry keep,Unbounded keep → ∀n,
    (∃k,n≤k ∧ keep k=true ∧ Double (read P v retry) k) ↔ H
  intervals : ∀launch keep,Unbounded keep → ∀n,
    (∃k,n≤k ∧ keep k=true ∧ PulsePair (trace P v launch) (20*k)) ↔ H

variable {P v : Word} {H : Prop}

theorem double (g : Emitter P v H) (retry : Nat → Nat) (k : Nat) :
    Double (read P v retry) k ↔ Half P v (20*k) := by
  rw [Double,Nat.mul_succ,Track.Latch.physical,Track.Latch.physical,witness g,
    and_iff_right (show 20*k%4=0 by omega)]

theorem response (g : Emitter P v H) (a : Regular P) (t : Tuned P) : Response P v H := by
  refine ⟨double g,interval t g,fun _ => aligned_half g a,every_twenty g a t,?_,
    fun b _ e => gaps g a t b e⟩
  intro retry keep e n
  simp only [double g,←interval t g false]
  exact gaps g a t false e n

theorem script {n : Nat} (p : Fin n → Two.Instr (Fin n)) (s : Two.Config (Fin n)) :
    Response Track.Latch.Script.P (Track.Latch.Script.word p s)
      (Halts (Two.step p) (Two.stopped p) s) :=
  response (Track.Latch.Script.correct p s) valid Track.Latch.Bell.tuned

end Rule30.Copper.Minuet
