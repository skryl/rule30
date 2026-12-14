import Rule30.TransitPanelGate
import Rule30.TransitPanelScan
import Rule30.TransitPanelSpread

/-!
Interpret a lane of the packed trace on four physical sites. Only the
two sites on their right need to fit the prescribed incoming signals.
-/
namespace Rule30.Transit.Panel
open Ruler
open Packed (ticks)

def Driven (x : Row) (j : Int) (r : Nat) :=
  r<32 ∧ ∀ t<ticks, frame x t (j+1)=(wall t).testBit (r+2*t+1) ∧
    frame x t (j+2)=(wall t).testBit (r+2*t+2)

namespace Packed

def trace (s : Cells) (r t : Nat) : Cells :=
  ⟨bit (A s.a) r t,bit (B s.a s.b) r t,bit (C s.a s.b s.c) r t,
    s.d ^^ bit (D s.a s.b s.c) r t⟩

variable {r t : Nat}

private theorem zero (s : Cells) (hr : r<32) : trace s r 0=s := by
  have ht : 0<ticks := by decide
  simp only [trace,A,B,C,D,invert_bit _ _ hr ht,total_zero _ hr,Bool.xor_false]

private theorem plus (w : Nat) (a : Bool) (hr : r<32) (ht : t+1<ticks) :
    bit (invert (total w) a) r (t+1)=(bit (invert (total w) a) r t ^^ bit w r t) := by
  rw [invert_bit _ _ hr ht,invert_bit _ _ hr (by omega),total_step _ hr ht,Bool.xor_assoc]

private theorem either (u v r t : Nat) :
    bit (u ||| v) r t=(bit u r t || bit v r t) := Nat.testBit_or u v _

private theorem feed_at (j : Nat) (hr : r<32) (ht : t<ticks) :
    bit (feed j 16) r t=(wall t).testBit (r+2*t+j) := feed_bit j t r ht hr

private theorem advance (s : Cells) (hr : r<32) (ht : t+1<ticks) :
    trace s r (t+1)=(trace s r t).step
      ((wall t).testBit (r+2*t+1)) ((wall t).testBit (r+2*t+2)) := by
  simp only [trace,Cells.step,A,B,C,D,plus _ _ hr ht,total_step _ hr ht,either,
    feed_at _ hr (show t<ticks by omega),Bool.xor_assoc]

theorem response_zero (a b c : Bool) (hr : r<32) :
    bit (response a b c) r 0=false := total_zero _ hr

theorem response_step (a b c : Bool) (hr : r<32) (ht : t+1<ticks) :
    bit (response a b c) r (t+1)=(bit (response a b c) r t ^^ !bit (C a b c) r t) := by
  rw [response,total_step _ hr ht,invert_bit _ _ hr (by omega),Bool.true_xor]

def parity : Nat → Bool
  | 0 => false
  | n+1 => !parity n

theorem affine (a b c : Bool) (hr : r<32) (ht : t<ticks) :
    bit (response a b c) r t=(bit (response a b false) r t ^^ (c && parity t)) := by
  induction t with
  | zero => simp [parity,response_zero _ _ _ hr]
  | succ t ih =>
    rw [response_step _ _ _ hr ht,response_step _ _ _ hr ht,ih (by omega),parity,C,C,
      invert_bit _ _ hr (by omega),invert_bit _ _ hr (by omega),Bool.false_xor]
    exact (show ∀ x y z u : Bool, ((x ^^ (y && z)) ^^ !(y ^^ u))=
      ((x ^^ !u) ^^ (y && !z)) by decide) _ _ _ _

end Packed

variable {x : Row} {j : Int} {r t : Nat}

theorem Driven.trace (h : Driven x j r) (ht : t<ticks) :
    cells (frame x t) j=Packed.trace (cells x j) r t := by
  induction t with
  | zero => rw [origin,Packed.zero _ h.1]
  | succ t ih =>
    have u := h.2 t (by omega)
    rw [add,tick,ih (by omega),u.1,u.2,Packed.advance _ h.1 ht]

end Rule30.Transit.Panel
