import Rule30.HiddenTileIvyPass

/-! Intermediate columns for a checked prefix calculation.
When every step retains at least eight cells, the first two
agree throughout the check for any eastern extension. -/
namespace Rule30.HiddenTile.Ivy
open Ruler (frame)
open Plan.Packed (ones)
open Stride (checkSteps elapsed)
open Packet (Has evolve)

def word (a : Nat) : Row := fun j => a.testBit j.toNat

theorem canonical (a n : Nat) : Has (word a) 0 n a := by
  intro i _
  simp [word]

theorem ideal (a t k : Nat) : frame (word a) t k=(evolve a t).testBit k := by
  have e := (canonical a (k+1+2*t)).after (m:=k+1) t (by omega) k (by omega)
  rw [frame,show (↑k:Int)+↑t=0+↑t+↑k by omega,←e]

variable {x y : Row} {n a w : Nat} {ds : List Bool}

private theorem loss (a : Nat) : Packet.loss (a &&& 63)≤6 :=
  (by decide +kernel : ∀u : Fin 64,Packet.loss u.val≤6)
    ⟨_,Nat.lt_succ_of_le Nat.and_le_right⟩

theorem shared (p : Has x 0 n a) (q : Has y 0 n a)
    (ok : checkSteps w 18 n a ds=true) (t k : Nat) (l : t<elapsed ds) (b : k<2) :
    frame x t k=frame y t k := by
  induction ds generalizing t n a x y with
  | nil => exact False.elim (Nat.not_lt_zero _ l)
  | cons d ds ih =>
    cases d with
    | false =>
      rw [checkSteps,Bool.and_eq_true,decide_eq_true_eq] at ok
      change t<1+elapsed ds at l
      by_cases u : t=0
      · rw [u,Ruler.origin,Ruler.origin,←show a.testBit k=x k by simpa using p k (by omega),
          ←show a.testBit k=y k by simpa using q k (by omega)]
      have next (z : Row) (h : Has z 0 n a) :
          Has (frame z 1) 0 (n-2) (evolve a 1) := by
        intro i li
        rw [frame,show (0:Int)+↑i+↑(1:Nat)=0+↑(1:Nat)+↑i by omega]
        exact h.after (m:=n-2) 1 (by omega) _ li
      rw [show t=1+(t-1) by omega,Ruler.add,Ruler.add y]
      exact ih (next _ p) (next _ q) ok.2 _ (by omega)
    | true =>
      rw [checkSteps,Bool.and_eq_true,decide_eq_true_eq] at ok
      change t<3+elapsed ds at l
      by_cases u : t<3
      · have eq (z : Row) (h : Has z 0 n a) : frame z t k=(evolve a t).testBit k := by
          rw [frame,show (↑k:Int)+↑t=0+↑t+↑k by omega]
          exact (h.after (m:=2) t (by omega) k b).symm
        rw [eq _ p,eq _ q]
      let r := n-Packet.loss ((a >>> (n-6)) &&& 63)
      have next (z : Row) (h : Has z 0 n a) :
          Has (frame z 3) 0 r (evolve (a &&& ones n) 3) := by
        intro i li
        rw [frame,show (0:Int)+↑i+↑(3:Nat)=0+↑(3:Nat)+↑i by omega]
        exact h.three (m:=r) ok.1 (by have := loss (a >>> (n-6));unfold r;omega) _ li
      rw [show t=3+(t-3) by omega,Ruler.add,Ruler.add y]
      exact ih (next _ p) (next _ q) ok.2 _ (by omega)

theorem inspected (p : Has x 0 n a) (ok : checkSteps w 18 n a ds=true)
    (t k : Nat) (l : t<elapsed ds) (b : k<2) : frame x t k=(evolve a t).testBit k := by
  rw [shared p (canonical _ _) ok _ _ l b,ideal]

end Rule30.HiddenTile.Ivy
