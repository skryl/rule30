import Rule30.CompassBellCrestSelectorCarry

namespace Rule30.HiddenTile.Selector.Cascade
open Ruler (frame)

def trace (x : Row) (j : Int) : Signal := fun t => frame x t j
def zeros (x : Row) (j : Int) : Signal := fun t => !(frame x t j)

def cube (x : Row) (j : Int) : Nat → Signal
  | 0 => trace x j
  | m+1 => add (cube x (j-2) m) (cube (toggle x (j-1)) (j-2) m)

theorem prior (x : Row) (j : Int) : trail x j=accumulate (zeros x j) := by
  funext t
  induction t with
  | zero => rfl
  | succ t ih => rw [trail,accumulate,ih];rfl

theorem edge (x : Row) (j : Int) :
    add (trace x (j-2)) (trace (toggle x (j-1)) (j-2))=accumulate (zeros x j) := by
  funext t
  have h := high x j
  rw [add,trace,trace,h.lowAt,h.same.read,←prior]
  exact (show ∀ a b : Bool,(a ^^ (a ^^ false ^^ ((true ^^ false) && b)))=b by decide)
    _ _

theorem mirror (x : Row) (j : Int) :
    add (zeros x (j-2)) (zeros (toggle x (j-1)) (j-2))=accumulate (zeros x j) := by
  rw [←edge]
  funext t
  rw [add,add,zeros,zeros,trace,trace]
  exact (show ∀ a b : Bool,(!a ^^ !b)=(a ^^ b) by decide) _ _

theorem many (x : Row) (j : Int) (m : Nat) (p : 0<m) :
    cube x j m=lift m (zeros x j) := by
  induction m generalizing x j with
  | zero => omega
  | succ m ih =>
    rw [cube]
    by_cases h : 0<m
    · rw [ih _ _ h,ih _ _ h,distribute,mirror,higher]
    rw [show m=0 by omega]
    exact edge x j

theorem across (x : Row) (j : Int) (k t : Nat) :
    (cube x j (2^k) t ^^ cube x j (2^k) (t+2^k))=(!frame x t j) := by
  rw [many x j _ (Nat.pow_pos (by decide)),delayed];rfl

theorem response (x : Row) (j : Int) (k t : Nat) (p : t<2^k) :
    cube x j (2^k) (t+2^k)=(!frame x t j) := by
  rw [many x j _ (Nat.pow_pos (by decide)),late _ _ _ p];rfl

end Rule30.HiddenTile.Selector.Cascade
