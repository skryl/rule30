import Rule30.CouplerStripeSwitchTowerDisplace
import Rule30.CouplerStripeSwitchTowerExact

/-! Even an unknown time offset on each row cannot disguise which
comparison result reached the two rank-m controllers. Every full
period contains a split followed by different memory operations. -/
namespace Rule30.WriteChain.Switch.Tower
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

open Quartet (reg setupTime Split Retains Responds Varies)
open Quartet.Signal (echo ranked recurring)

def Changes (x y : Row) (i j : Int) (s t u L : Nat) :=
  ∃v,u≤v ∧ v<u+L ∧ Split x y i j (s+v) (t+v) ∧
    (Retains x i (s+v+1) ↔ ¬Retains y j (t+v+1))

variable {x y : Row} {i j : Int} {n s t u L m : Nat}

theorem changes (h : Responds (reg x i s) (reg y j t) u L) :
    Changes x y i j s t u L := by
  obtain ⟨v,a,b,e⟩ := h.writes u (Nat.le_refl _)
  exact ⟨v,a,b,e,e.choose.1⟩

def settles (x : Row) (i : Int) (m : Nat) := ready x i m+setupTime (span m)

theorem crossed {k : Nat} (h : Live x (offset k+57)) (g : Live y (offset n+237)) (p : 0<m)
    (a : settles x (offset k+57) m≤s+u) (b : settles y (offset n+237) m≤t+u) :
    Responds (reg x (pos x (offset k+57) m) s) (reg y (pos y (offset n+237) m) t) u (2*span m) := by
  have e := h.engine p
  have f := g.engine p
  have z : Varies (reg x (pos x (offset k+57) m) s) (reg y (pos y (offset n+237) m) t) := by
    intro d v stable
    apply displace h n g (h.reaches m) (g.reaches m) s t (u+d)
    unfold settles at a b
    exact echo Quartet.Signal.checked ranked e f (by omega) (by omega) v (fun k l => stable k (by omega))
  exact z.responds (recurring e a) (recurring f b) (Nat.mul_pos (by decide) (positive _))

theorem pair (n : Nat) (p : 0<m)
    (a : settles (compare 0 n) 57 m≤s+u) (b : settles (slow n) (offset n+237) m≤t+u) :
    Changes (compare 0 n) (slow n) (pos (compare 0 n) 57 m)
      (pos (slow n) (offset n+237) m) s t u (2*span m) :=
  changes (crossed (k:=0) (left n) (right n) p a b)

end Rule30.WriteChain.Switch.Tower
