import Rule30.TwoSixLogObserve

/-!
The physical input to the observer is just the current word
from the rightmost through the leftmost one, including both.
Neither absolute site coordinates nor a support bound is supplied.
-/
namespace Rule30.Two.Six.Log
open Ray (Table)
open Ray.Field (Board Calibrated)
open Ruler (frame)

def RightEdge (x : Row) (r : Int) := x r=true ∧ ∀ j>r, x j=false

def support (x : Row) (v : List Bool) :=
  ∃ l r : Int, Center.Edge x l ∧ RightEdge x r ∧
    v=List.ofFn (fun j : Fin ((r-l).toNat+1) => x (r-↑j.val))

theorem unique_right {x : Row} {r k : Int} (a : RightEdge x r) (b : RightEdge x k) : r=k := by
  rcases Int.lt_trichotomy r k with e|e|e
  · exact False.elim (Bool.noConfusion (b.1.symm.trans (a.2 _ e)))
  · exact e
  exact False.elim (Bool.noConfusion (a.1.symm.trans (b.2 _ e)))

theorem unique_support {x : Row} {u v : List Bool} (a : support x u) (b : support x v) : u=v := by
  obtain ⟨l,r,h,g,rfl⟩ := a
  obtain ⟨l',r',h',g',rfl⟩ := b
  rw [Ray.Field.same_left h h',unique_right g g']

variable {m : Nat}

theorem ends (p : Table m) (c : Ray.State m) (t : Nat) :
    support (run (Ray.Field.encoder.row (input p c)) t) (strip ((install p c).after t)) := by
  let s := install p c
  let x := s.row
  have a : Center.Edge x (14-↑s.width) := by
    have g := Ray.Field.edge (input p c)
    have z : Ray.Field.left (input p c)=14-↑s.width := by
      unfold s install Ray.Field.left Ray.Field.board;dsimp only;omega
    rw [z] at g
    exact g
  have h := (calibration_at (initial p c)).after t
  have b : RightEdge (run x t) (14+↑t) := by
    refine ⟨h.high,?_⟩
    intro j l
    have z := h.empty (j-↑t) (by omega)
    change run x t (j-↑t+↑t)=false at z
    rwa [Int.sub_add_cancel] at z
  change support (run x t) (strip (s.after t))
  refine ⟨_,_,a.after t,b,?_⟩
  rw [show (14+↑t-(14-↑s.width-↑t):Int).toNat=(s.after t).width by
    simp only [Board.after];omega]
  unfold strip
  congr 1
  funext j
  change run x t (14-↑j.val+↑t)=run x t (14+↑t-↑j.val)
  rw [show 14-↑j.val+↑t=(14+↑t-↑j.val:Int) by omega]

theorem single_row (p : Table m) (c : Ray.State m) :
    Halts (Two.step p) (Two.stopped p) c ↔
      ∃ t v, support (run (Ray.Field.encoder.row (input p c)) t) v ∧ observe v=true := by
  rw [observed]
  apply exists_congr
  intro t
  constructor
  · exact fun g => ⟨_,ends p c t,g⟩
  rintro ⟨v,a,b⟩
  rw [unique_support (ends p c t) a]
  exact b

end Rule30.Two.Six.Log
