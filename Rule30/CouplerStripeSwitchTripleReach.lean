import Rule30.CouplerStripeSwitchTripleApart
import Rule30.CouplerStripeSwitchTriplePass

/-! Changing the selected command changes later writes at every
positive rank, even if each trajectory is sampled at its own phase. -/
namespace Rule30.WriteChain.Switch.Triple
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

open Tower (pos ready span settles Changes)
open Quartet (reg delta Responds Varies)
open Quartet.Signal (echo checked ranked recurring isolate)

def tap (m : Input) (k : Nat) := pos (field m) (port m) k
def start (m : Input) (k : Nat) := settles (field m) (port m) k
def stream (m : Input) (k s : Nat) := reg (field m) (tap m k) s

variable {m n : Input} {k s t u : Nat}

theorem respond (z : code m≠code n) (p : 0<k)
    (a : start m k≤s+u) (b : start n k≤t+u) :
    Responds (stream m k s) (stream n k t) u (2*span k) := by
  have h := live m
  have g := live n
  have f := h.engine p
  have r := g.engine p
  have v : Varies (stream m k s) (stream n k t) := by
    intro d w stable
    apply z
    apply aligned (s:=s) (t:=t) (d:=u+d) (h.reaches k) (g.reaches k)
    unfold start settles at a b
    exact echo checked ranked f r (by omega) (by omega) w (fun i l => stable i (by omega))
  exact v.responds (recurring f a) (recurring r b) (Nat.mul_pos (by decide) (Tower.positive _))

theorem split (z : code m≠code n) (p : 0<k)
    (a : start m k≤s+u) (b : start n k≤t+u) :
    Changes (field m) (field n) (tap m k) (tap n k) s t u (2*span k) :=
  Tower.changes (respond z p a b)

theorem identify (p : 0<k) (a : start m k≤s) (b : start n k≤t)
    (same : (∀v,v<2*span k → stream m k s v=stream n k t v) ∨
      (∀v,v<2*span k → delta (stream m k s) v=delta (stream n k t) v)) :
    code m=code n := by
  apply Classical.byContradiction
  intro v
  have w := respond v p (s:=s) (t:=t) (u:=0) a b
  obtain ⟨⟨i,_,l,r⟩,⟨j,_,z,f⟩⟩ := isolate w 0 (Nat.le_refl _)
  exact same.elim (fun w => r (w i (by omega))) (fun w => f (w j (by omega)))

end Rule30.WriteChain.Switch.Triple
