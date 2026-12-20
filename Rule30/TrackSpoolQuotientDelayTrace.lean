import Rule30.TrackSpoolQuotientDelayAfter
import Rule30.TrackSpoolQuotientDelayCompactSource

/-!
Five adjacent cells after two generated decisions identify four
independent bits. The first two were the original selector bits on
the input tape. The last two are the two commands actually issued.
This also holds if the commands were overwritten at their separate
dates for the causal test. All x arguments are in the moving frame.
-/
namespace Rule30.TrackSpool.Quotient.Delay.Compact.Trace
open Order (Word)
open HiddenTile HiddenFollow.Phase
open Arithmetic (Unitriangular Transform)
open HiddenTile.Relay (put)
open Ruler (frame)
set_option Elab.async false
set_option maxHeartbeats 3000000
set_option maxRecDepth 6000

structure Marks where
  a : Bool
  b : Bool
  e : Bool
  f : Bool
  deriving DecidableEq

def execute (x : Row) (e f : Bool) :=
  frame (put (frame (put x (-8) e) 2) (-8) f) 1

def finalCode (a b e f : Bool) :=
  tick (Cascade.change (Select.advance (write a b e) 2) 4 f)

def header (v : Nat → Bool) :=
  (v 0).toNat+2*(v 1).toNat+4*(v 2).toNat+8*(v 3).toNat+16*(v 4).toNat

def parse (n : Nat) : Marks :=
  ⟨(0x14214211:Nat).testBit n,(0x24114121:Nat).testBit n,
    (0x34084038:Nat).testBit n,(0x5339:Nat).testBit n⟩

def observe (x : Row) := parse (header fun i => x (-12+↑i))

theorem checked : ∀a b e f : Bool,
    parse (header (finalCode a b e f).testBit)=⟨a,b,e,f⟩ ∧
    (finalCode a b e f).testBit 4=(!f) ∧
    (Select.advance (write a b e) 2).testBit 4=more e a b ∧
    (Select.advance (cells a b) 3).testBit 2=(a || b) ∧
    (Select.advance (cells a b) 3).testBit 1=(a && b) := by
  decide +kernel

variable {x : Row} {a b : Bool}
theorem second (h : Strip x (-12) 12 (cells a b)) (e : Bool) :
    Strip (frame (put x (-8) e) 2) (-12) 8 (Select.advance (write a b e) 2) :=
  Select.steps (Cascade.edit h 4 e) 2

theorem test (h : Strip x (-12) 12 (cells a b)) (e f : Bool) :
    observe (execute x e f)=⟨a,b,e,f⟩ ∧ execute x e f (-8)=(!f) := by
  have u : Strip (execute x e f) (-12) 6 (finalCode a b e f) :=
    Select.steps (Cascade.edit (second h e) 4 f) 1
  refine ⟨?_,(u 4 (by decide)).trans (checked a b e f).2.1⟩
  rw [observe,←(checked a b e f).1,header,header]
  simp only [u 0 (by decide),u 1 (by decide),u 2 (by decide),u 3 (by decide),u 4 (by decide)]

theorem adjacent (h : Strip x (-12) 12 (cells a b)) :
    frame x 3 (-10)=(a || b) ∧ frame x 3 (-11)=(a && b) := by
  obtain ⟨s,t⟩ := (checked a b false false).2.2.2
  exact ⟨((Select.steps h 3) 2 (by decide)).trans s,((Select.steps h 3) 1 (by decide)).trans t⟩

theorem unchanged {j : Int} {e : Bool} (h : x j=e) : put x j e=x := by
  funext k
  rw [put]
  split
  · subst k;exact h.symm
  rfl

theorem unedited (h : Strip x (-12) 12 (cells a b)) :
    execute x (a || b) (a && b)=frame x 3 := by
  have k : x (-8)=(a || b) := (h 4 (by decide)).trans (Compact.checked a b).1
  have g : frame (put x (-8) (a || b)) 2 (-8)=(a && b) :=
    ((second h (a || b)) 4 (by decide)).trans
      ((checked a b (a || b) false).2.2.1.trans (carry a b))
  rw [execute,unchanged g,unchanged k,←Ruler.add]

end Rule30.TrackSpool.Quotient.Delay.Compact.Trace
