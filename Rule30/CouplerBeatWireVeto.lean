import Rule30.CouplerBeatWire
import Rule30.CouplerBeatVeto

/-! Independent single-site veto and injection reach every station.
The ordinary transmission theorems in BeatWire use no edits. -/
namespace Rule30.Coupler.Beat
open Center.Reverse (word short crop)
open Center (word_bit driven)
set_option maxRecDepth 8192
set_option maxHeartbeats 460000
set_option Elab.async false

variable {x y : Row} {a b p i : Int} {n k m t : Nat}

def watch (x : Row) (a : Int) (k m t : Nat) (u : Bool) :=
  0<t ∧ diagnostic x a k (t-1) u (site a m-1)=false ∧
    diagnostic x a k t u (site a m-1)=false

theorem beforeEdit (x : Row) (a : Int) (k m : Nat) (u : Bool) (d : t≤8*k) :
    diagnostic x a k t u (site a m-1)=run x t (site a m-1) := by
  rw [diagnostic]
  split
  · rfl
  rw [show t=8*k by omega,Nat.sub_self,run,write,if_neg (by unfold site;omega)]

theorem editBefore (u : Bool) (d : t≤8*k) :
    watch x a k m t u ↔ Pair x (site a m-1) t := by
  rw [watch,Pair,beforeEdit x a k m u (by omega : t-1≤8*k),beforeEdit x a k m u d]

theorem editAfter (u : Bool) (d : 8*k<t) :
    watch x a k m t u ↔ Pair (write (run x (8*k)) a u) (site a m-1) (t-8*k) := by
  rw [watch,Pair,diagnostic,diagnostic,if_neg (by omega),if_neg (by omega),
    show t-1-8*k=t-8*k-1 by omega,and_iff_right (by omega : 0<t),
    and_iff_right (by omega : 0<t-8*k)]

theorem blockWire (h : Ready x a) (g : FirstLow x a k) (d : t<hit k m+16) :
    ¬watch x a k m t true := by
  by_cases e : t≤8*k
  · rw [editBefore _ e]
    exact westProtected h g.2 (by unfold hit;omega)
  rw [editAfter _ (by omega)]
  have w : Through (write (run x (8*k)) a true) a 1 := by
    intro i l
    rw [show i=0 by omega]
    simp [Low,run,write]
  exact westProtected (writeReady (ready h g.2) _) w (by unfold hit at *;omega)

theorem sendWire (h : Ready x a) (g : Through x a k) (m : Nat) :
    watch x a k m (hit k m+8) false ∧ ∀t<hit k m+8,¬watch x a k m t false := by
  have r := writeReady (ready h g) false
  have y : FirstLow (write (run x (8*k)) a false) a 0 :=
    ⟨by simp [Low,run,write],fun j l => by omega⟩
  have p := distant r y m
  constructor
  · rw [editAfter _ (by unfold hit;omega),show hit k m+8-8*k=hit 0 m+8 by unfold hit;omega]
    exact p.1
  intro j l
  by_cases z : j≤8*k
  · rw [editBefore _ z]
    exact westProtected h g l
  rw [editAfter _ (by omega)]
  exact p.2 _ (by unfold hit at *;omega)

end Rule30.Coupler.Beat
