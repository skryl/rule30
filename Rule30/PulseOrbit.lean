import Rule30.PulseReady
import Rule30.PulseFlip

/-!
An unlimited sequence of two operations on a traveling signal.
An OR takes a literal payload in a single cell. A NOT exchanges
the two possible positions. Neither uses the running value when
preparing any future instruction.
-/
namespace Rule30.Rotor.Front.Pulse
open Ruler

def step (x : Bool) : Code → Bool
  | none => !x
  | some b => x || b

def value (p : Program) (x : Bool) : Nat → Bool
  | 0 => x
  | i+1 => step (value p x i) (p i)

def cost (f : Code → Nat) (p : Program) : Nat → Nat
  | 0 => 0
  | i+1 => cost f p i + f (p i)

def stage (p : Program) (y : Row) (i : Nat) :=
  shift (frame y (cost ticks p i)) (-↑(cost width p i))

def site (p : Program) (i : Nat) : Int := -2456-↑(cost width p i)+↑(cost ticks p i)

variable {p : Program} {i : Nat} {y : Row} {x : Bool}

theorem Active.result (a : Active p i x y) : Return (p i) (step x (p i)) y := by
  cases h : p i with
  | none =>
    cases x
    · exact flipFEnd (a.load h (w:=flipFWord) (by decide +kernel))
    · exact flipTEnd (a.load h (w:=flipTWord) (by decide +kernel))
  | some b =>
    cases b <;> cases x
    · exact keepFEnd (a.load h (w:=keepFWord) (by decide +kernel))
    · exact keepTEnd (a.load h (w:=keepTWord) (by decide +kernel))
    · exact setFEnd (a.load h (w:=setFWord) (by decide +kernel))
    · exact setTEnd (a.load h (w:=setTWord) (by decide +kernel))

theorem Active.update (a : Active p i x y) :
    Active p (i+1) (step x (p i)) (shift (frame y (ticks (p i))) (-↑(width (p i)))) :=
  a.next a.result

theorem stage_zero (p : Program) (y : Row) : stage p y 0=y := by
  funext j
  simp [stage,shift,cost,origin]

theorem stage_next (p : Program) (y : Row) (i : Nat) :
    stage p y (i+1)=shift (frame (stage p y i) (ticks (p i))) (-↑(width (p i))) := by
  rw [stage,stage,cost,cost,add,move]
  funext j;unfold shift;congr 1;omega

theorem Active.orbit (a : Active p 0 x y) (i : Nat) :
    Active p i (value p x i) (stage p y i) := by
  induction i with
  | zero => rw [stage_zero,value];exact a
  | succ i ih => rw [stage_next,value];exact ih.update

theorem observe (a : Active p 0 x y) (i : Nat) :
    run y (cost ticks p i) (site p i)=value p x i ∧
    run y (cost ticks p i) (site p i-2)=(p i).getD true ∧
    run y (cost ticks p i) (site p i-6)=(p i).isNone := by
  have r := (a.orbit i).read
  unfold stage shift frame at r
  rw [show (-2456:Int)+ -↑(cost width p i)+↑(cost ticks p i)=site p i by unfold site;omega,
      show (-2458:Int)+ -↑(cost width p i)+↑(cost ticks p i)=site p i-2 by unfold site;omega,
      show (-2462:Int)+ -↑(cost width p i)+↑(cost ticks p i)=site p i-6 by unfold site;omega] at r
  exact r

theorem gate (a : Active p 0 x y) (i : Nat) :
    run y (cost ticks p (i+1)) (site p (i+1))=
      if run y (cost ticks p i) (site p i-6) then !run y (cost ticks p i) (site p i)
      else run y (cost ticks p i) (site p i) || run y (cost ticks p i) (site p i-2) := by
  rw [(observe a _).1,(observe a _).2.2,(observe a _).1,(observe a _).2.1,value]
  cases p i <;> rfl

end Rule30.Rotor.Front.Pulse
