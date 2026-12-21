import Rule30.ComplexityGapOdd

/-! Exact decoding at distance eight. From four ticks of the ray
before the last zero, recover the values at the *first* two rays.
The first value must vanish. The next one is the protected bit. -/
namespace Rule30.Complexity.Gap.Pair
open Carrier Odd
set_option Elab.async false
set_option maxHeartbeats 1700000

abbrev Key := Bool × Bool × Bool
def next (w : Key) (d : Bool) : Key := (w.2.1,w.2.2,d)
def pin (x : Row) (t : Nat) := cell x 8 1 t
def key (x : Row) (t : Nat) : Key := (pin x t,pin x (t+1),pin x (t+2))
def v5 (a b : Bool) := localRule b a a
def v4 (a b : Bool) := localRule b (v5 a b) a
def v3 (a b c : Bool) := localRule (v5 b c) (v4 a b) (v5 a b)
def v2 (a b c : Bool) := localRule (v4 b c) (v3 a b c) (v4 a b)
def bit (w : Key) (d : Bool) :=
  let (a,b,c) := w
  localRule (v3 b c d) (v2 a b c) (v3 a b c)
def check (w : Key) (d : Bool) :=
  let (a,b,c) := w
  localRule (v2 b c d) (bit w d) (v2 a b c)

variable {x : Row}

theorem decode (h : low x 8) (t : Nat) :
    ray x t 0=check (key x t) (pin x (t+3)) ∧
    ray x t 1=bit (key x t) (pin x (t+3)) := by
  have z (r : Nat) : cell x 8 0 r=false := h r
  have r6 (r : Nat) : cell x 8 2 r=pin x r := by
    rw [back x 8 0,z,z]
    simp [pin]
  have r5 (r : Nat) : cell x 8 3 r=v5 (pin x r) (pin x (r+1)) := by
    rw [back x 8 1,r6]
    rfl
  have r4 (r : Nat) : cell x 8 4 r=v4 (pin x r) (pin x (r+1)) := by
    rw [back x 8 2,r6,r5,r6]
    rfl
  have r3 (r : Nat) : cell x 8 5 r=v3 (pin x r) (pin x (r+1)) (pin x (r+2)) := by
    rw [back x 8 3,r5,r4,r5]
    rfl
  have r2 (r : Nat) : cell x 8 6 r=v2 (pin x r) (pin x (r+1)) (pin x (r+2)) := by
    rw [back x 8 4,r4,r3,r4]
    rfl
  have r1 : cell x 8 7 t=bit (key x t) (pin x (t+3)) := by
    rw [back x 8 5,r3,r2,r3]
    rfl
  refine ⟨?_,r1⟩
  change cell x 8 8 t=_
  rw [back x 8 6,r2,r1,r2]
  rfl

def edges (u v : Key) (a b : Bool) :=
  !check u a && !check v b && (bit u a ^^ bit v b)

structure Two (x y : Row) : Prop where
  x0 : low x 0
  y0 : low y 0
  x8 : low x 8
  y8 : low y 8
  apart : ∀t,ray x t 1≠ray y t 1

theorem Two.step {x y : Row} (h : Two x y) (t : Nat) :
    edges (key x t) (key y t) (pin x (t+3)) (pin y (t+3))=true := by
  obtain ⟨a,b⟩ := decode h.x8 t
  obtain ⟨c,d⟩ := decode h.y8 t
  rw [edges,←a,←b,←c,←d,h.x0,h.y0]
  have n := h.apart t
  cases e : ray x t 1 <;> cases f : ray y t 1 <;> simp_all

theorem Two.prepare {x y : Row} (g : Agree 0 x y) (a : low x 0)
    (b : low x 8) (c : low y 8) (r : x 1≠y 1) : Two x y := by
  refine ⟨a,fun t => ((g.after t _ (by decide)).symm.trans (a t)),b,c,?_⟩
  intro t
  induction t with
  | zero => simpa [ray,run] using r
  | succ t ih =>
    rw [advance,advance y,show (1:Int)-1=0 by decide,←g.after t 0 (by decide),
      ←g.after t (1-2) (by decide),a]
    simpa [localRule] using ih

end Rule30.Complexity.Gap.Pair
