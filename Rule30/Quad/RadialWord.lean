import Rule30.Quad.Radial

/-!
Packed replay for the whole half-row to the right of each gate.
-/
namespace Rule30.Quad.Radial
open Compact (Suffix drive back)
open Flight (project)
open Center (driven)

def cycle (d a : Nat) :=
  drive (back (project (driven a true)) (14+d)) 213 8

def history (d a : Nat) : Nat → Nat
  | 0 => a
  | k+1 => cycle d (history d a k)

variable {x : Row} {j : Int} {d a : Nat}

theorem Ready.move (h : Ready x j d) (s : Suffix x (j+1) a) :
    Suffix (run x (duration d)) (j+↑d+1) (cycle d a) := by
  have w : x j=true := by
    rw [Ready,←fixed] at h
    exact h.head
  have z := s.pulse
  rw [w] at z
  have f := Flight.project_ok h.issue.1 z
  rw [show step x = run x 1 by rfl,←run_add] at f
  have u := f.back (n:=14+d) h.depart.2 h.depart.1 (top d)
  rw [←run_add,show j-14+↑(14+d)=j+↑d by omega] at u
  rw [duration,run_add]
  exact u.script (Flight.deliver h.arrive.1 h.arrive.2).2.2

theorem replay (d a k : Nat) :
    Suffix (epoch (seed d a) d k) (origin 0 d k+1) (history d a k) := by
  induction k with
  | zero => simpa [origin,epoch,history,run] using initial d a
  | succ k ih =>
    rw [history,epoch,origin,Nat.succ_mul,run_add,Nat.succ_mul,Int.natCast_add,←Int.add_assoc]
    exact ((prepared d a).all k).move ih

theorem pair (d a k : Nat) :
    old (seed d a) 0 d k=(history d a k).testBit 0 ∧
    fresh (seed d a) 0 d k=(history d a k).testBit 1 := by
  constructor
  · simpa [old] using (replay d a k 0).symm
  rw [fresh,(replay d a k 1),show origin 0 d k+1+↑(1:Nat)=origin 0 d k+2 by omega]

end Rule30.Quad.Radial
