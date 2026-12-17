import Rule30.BobbinPinEast

/-! On one simultaneous physical row there are unboundedly many rereadable highs outside the alarm. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Pin
open HiddenTile.Ivy.Fifo (Word line)
open Rotor.Front.Pair.Compass
open Queue.Fast (Clock Top)
open Queue.Binary (age body)
open Queue.Tower.Sentry.Canal hiding First first
open Watched.Control.Motion.Vault.Ray (walk)
open QueueVeto.Frontier.Dual (Loaded strip)
open Ruler (frame)
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 1200000

variable {w : Word} {i j k m n t : Nat} {a b : Bool}

def Many (w : Word) (m : Nat) :=
  ∃ f : Fin m → Nat,(∀ j k, f j=f k → j=k) ∧ ∀ j,w[f j]?=some true ∧ f j+12≤w.length

theorem scanLe (v : Word) (p : Digit) : (scan p v).ones.length≤v.length := by
  induction v generalizing p with
  | nil => exact Nat.le_refl _
  | cons d v ih =>
    have r := ih (p+1)
    cases d <;> simp [scan,pre] <;> omega

theorem locations (p : Digit) (h : m+12≤(scan p w).ones.length) : Many w m := by
  induction w generalizing m p with
  | nil => rw [scan] at h;simp at h
  | cons d v ih =>
    cases d
    · have b : m+12≤(scan (p+1) v).ones.length := by simpa [scan,pre] using h
      obtain ⟨f,u,a⟩ := ih _ b
      refine ⟨fun j => f j+1,fun j k l => u _ _ (Nat.succ.inj l),fun j => ?_⟩
      have g := a j
      simp only [List.getElem?_cons_succ,List.length_cons]
      exact ⟨g.1,by omega⟩
    cases m with
    | zero => exact ⟨Fin.elim0,fun j => Fin.elim0 j,fun j => Fin.elim0 j⟩
    | succ m =>
      have b : m+12≤(scan (p+1) v).ones.length := by
        simp [scan,pre] at h;omega
      obtain ⟨f,u,a⟩ := ih _ b
      refine ⟨Fin.cases 0 (fun j => f j+1),?_,?_⟩
      · intro j k
        cases j using Fin.cases <;> cases k using Fin.cases <;>
          simp
        exact u _ _
      intro j
      cases j using Fin.cases with
      | zero =>
        have q := scanLe v (p+1)
        simp only [Fin.cases_zero,List.length_cons]
        exact ⟨rfl,by omega⟩
      | succ j =>
        have g := a j
        simp only [Fin.cases_succ,List.getElem?_cons_succ,List.length_cons]
        exact ⟨g.1,by omega⟩

theorem apart (e : j≠k) : site i j≠site i k := by
  unfold site point addr
  have f : i+1+j≠i+1+k := by omega
  rcases Nat.lt_or_gt_of_ne f with b|b
  · have := (clock true true).decreasing b;omega
  have := (clock true true).decreasing b;omega

theorem many (m T : Nat) :
    ∃ i,14≤i ∧ T<time true true i ∧ Many (line source (input true true) i) m := by
  let i := Seam.spine (input true true) 14 (T+m+12)
  have r := Seam.march ancestor (T+m+12)
  have f (n : Nat) : n≤time true true n := by
    induction n with
    | zero => exact Nat.zero_le _
    | succ n ih => exact Nat.lt_of_le_of_lt ih (order (Nat.lt_succ_self n))
  have g := f i
  refine ⟨i,?_,?_,locations (phase i) ?_⟩
  · unfold i at *;omega
  · unfold i at *;omega
  change m+12≤(read (input true true) i).ones.length
  unfold i at *;omega

end Rule30.ForwardLoom.Bobbin.Fifo.Pin
