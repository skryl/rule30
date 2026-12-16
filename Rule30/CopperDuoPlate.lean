import Rule30.CopperDuoPanel

/-! The same quiet reference as Loop. At the end of a full strip
return its eastern data satisfy the required alternative. -/
namespace Rule30.Copper.Duo
open Rotor.Front.Pair.Compass
open Queue.Fast (Clock Top)
open Ruler (frame)
open DoubleTape (Returns)
open Loop (Setup)
open Queue.Tower.Sentry.Canal
open QueueVeto.Generated (rank ref anchor delay distance offset empty nonzero calm)
open QueueVeto.Generated (Match stamp detector captured tested)
open Equal (pin roof west position topPosition strict)

def liftRow (x : Row) : Row := fun i => x (i-1)
theorem lifted (x : Row) (t : Nat) (i : Int) : run (liftRow x) t i=run x t (i-1) := by
  induction t generalizing i with
  | zero => rfl
  | succ t ih =>
    rw [run,step,ih,ih,ih,run,step,show i+1-1=i-1+1 by omega]

def plate (k : Nat) (a b : Bool) : Row := fun i =>
  if i≤31 then lay 0 4 (key a b) i else Loop.tail k (i-1)

theorem ready (k : Nat) (a b : Bool) : Enabled (plate k a b) 0 a b := by
  refine ⟨?_,?_,?_⟩
  · intro i
    rw [plate,if_pos (by omega),Queue.Tower.Sentry.Canal.lower]
  · intro i l
    rw [plate,if_pos (by omega),Queue.Tower.Sentry.Canal.upper]
  cases e : Loop.direct k with
  | true =>
    left;rw [plate,if_neg (by decide)]
    exact (Loop.selected k).trans e
  | false =>
    right
    intro i l
    rw [plate,if_neg (by omega),Loop.stripped k e _ (by omega) (by omega)]

theorem stopped (k : Nat) (a b : Bool) (i : Int) (l : ↑(delay k)<i) :
    plate k a b i=false := by
  have z : ∀ t : Nat, ∀ j : Int, ↑t<j → run anchor t j=false := by
    intro t
    induction t with
    | zero => exact empty
    | succ t ih =>
      intro j hj
      rw [run,step,ih _ (by omega),ih _ (by omega),ih _ (by omega)]
      rfl
  rw [plate,if_neg (by unfold delay at l;omega),Loop.tail]
  exact z _ _ (by unfold delay at *;omega)

theorem unchanged (k : Nat) (a b : Bool) (i : Int) (h : i≠29) (g : i≠31) :
    plate k a b i=plate k true true i := by
  by_cases p : 31<i
  · rw [plate,plate,if_neg (by omega),if_neg (by omega)]
  by_cases u : i≤0
  · rw [plate,plate,if_pos (by omega),if_pos (by omega),lay,lay,if_pos u,if_pos u]
  have t : ∀ a b : Bool, ∀ j : Fin 31, j.val≠28 → j.val≠30 →
      (key a b).testBit j.val=(key true true).testBit j.val := by decide +kernel
  rw [plate,plate,if_pos (by omega),if_pos (by omega),lay,lay,if_neg u,if_neg u]
  exact t _ _ ⟨(i-0-1).toNat,by omega⟩ (by simp;omega) (by simp;omega)

end Rule30.Copper.Duo
