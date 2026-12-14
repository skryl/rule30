import Rule30.Quad.ShuttleOrbit

/-!
The full data half-row has no bounded register assumption. These
word transitions hold on every pass for every finite input.
-/
namespace Rule30.Quad.Shuttle
open Compact (Suffix)
open Center (driven)
open Radial (put)

def stored (p : Stage) (a : Nat) := depart p.save 0 a
def reloaded (p : Stage) (w : Nat) := collect p.save w
def visited (p : Stage) (d w : Nat) := depart p.read d (reloaded p w)
def before (p : Stage) (d a : Nat) := visited p d (stored p a)
def commit (p : Stage) (u : Nat) := collect p.read (driven u true)
def proceed (p : Stage) (d a : Nat) := commit p (before p d a)

def history (p q : Stage) (d a : Nat) : Nat → Nat
  | 0 => a
  | k+1 => proceed q d (proceed p d (history p q d a k))

variable {x : Row} {j : Int} {p q : Stage} {d a : Nat}

theorem Ready.written (h : Ready x j p q d) (s : Suffix x (j+1) a) :
    Suffix (run x p.store) (p.slot j+1) (stored p a) := by
  rw [Ready,rotate p q d] at h
  have u := Shuttle.written (n:=p.save) (d:=0) h s
  rw [Int.natCast_zero,Int.add_zero] at u
  exact u

theorem Archive.reloaded (h : Archive x j p q d) (s : Suffix x (p.slot j+1) a) :
    Suffix (run x (delay p.save)) (j+1) (Shuttle.reloaded p a) := collected h s

theorem Archive.visited (h : Archive x j p q d) (s : Suffix x (p.slot j+1) a) :
    Suffix (run x (p.wait d)) (p.tap j d+1) (Shuttle.visited p d a) := by
  rw [Stage.wait,run_add]
  exact written h.restore.1 (h.reloaded s)

theorem Ready.visited (h : Ready x j p q d) (s : Suffix x (j+1) a) :
    Suffix (run x (p.access d)) (p.tap j d+1) (before p d a) := by
  rw [show p.access d=p.store+p.wait d by unfold Stage.access Stage.restore Stage.wait; omega,
    run_add]
  exact h.store.1.visited (h.written s)

theorem Listen.completed (h : Listen x j p q d) (s : Suffix x (p.tap j d+1) a) :
    Suffix (run x (finish p.read)) (j+↑d+1) (Shuttle.commit p a) := by
  have z : x (p.tap j d)=true := Motion.Left.head h
  have u := s.pulse
  rw [z] at u
  rw [finish,run_add]
  exact collected (issue h).1 u

theorem Ready.proceed (h : Ready x j p q d) (s : Suffix x (j+1) a) :
    Suffix (run x (p.duration d)) (j+↑d+1) (Shuttle.proceed p d a) := by
  rw [Stage.duration,run_add]
  exact h.access.1.completed (h.visited s)

theorem Ready.operand (h : Ready x j p q d) (s : Suffix x (j+1) a) :
    Shuttle.operand x j p d=(before p d a).testBit 1 := by
  rw [Shuttle.operand, (h.visited s 1),show p.tap j d+1+↑(1:Nat)=p.tap j d+2 by omega]

theorem replay (p q : Stage) (d a k : Nat) :
    Suffix (epoch (seed p q d a) p q d k) (origin 0 d k+1) (history p q d a k) := by
  induction k with
  | zero => simpa [epoch,origin,run,history] using initial p q d a
  | succ k ih =>
    have h := (prepared p q d a).all k
    rw [epoch,Nat.succ_mul,period,run_add,run_add,history,
      show origin 0 d (k+1)=origin 0 d k+↑d+↑d by unfold origin;rw [Nat.succ_mul];omega]
    exact h.commit.1.proceed (h.proceed ih)

/-- A replacement of the low bit at the remote record. -/
def overwrite (w : Nat) (b : Bool) := (w/2)*2+b.toNat

theorem replaced (s : Suffix x j a) (b : Bool) :
    Suffix (put x j b) j (overwrite a b) := by
  have e : (overwrite a b).testBit 0=b ∧ (overwrite a b)/2=a/2 := by
    rw [Nat.testBit_zero,overwrite]
    cases b <;> simp <;> omega
  intro i
  cases i with
  | zero => rw [e.1,put,if_pos (by omega)]
  | succ i =>
    rw [Nat.testBit_succ,e.2,←Nat.testBit_succ,put,if_neg (by omega)]
    exact s _

theorem Archive.replay (h : Archive x j p q d) (s : Suffix x (p.slot j+1) a) (b : Bool) :
    Suffix (run (replaceRecord x j p b) (p.wait d)) (p.tap j d+1)
      (Shuttle.visited p d (overwrite a b)) := (h.select b).1.visited (replaced s b)

end Rule30.Quad.Shuttle
