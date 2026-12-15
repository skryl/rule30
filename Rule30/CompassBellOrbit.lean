import Rule30.CompassBellProgram

/-!
One observer for all program lengths. The actual alarm sample is
an unmodified Rule 30 cell at a fixed ray and delay. Only designated
times qualify. The theorem does not remove the launch condition.
-/

namespace Rule30.Rotor.Front.Pair.Compass.Bell
open Pulse (Word)
open Plan (Target)
open CTS (Config next halted initial)
open Ruler (frame)

def install (p : Target) := code p (program p)
def input (p : Target) (w : Word) := (install p).row w
def radius (p : Target) (w : Word) := bound p (program p) w
def clock (B : Nat) (x : Row) := Span.time (inspect decoder) B x

def atTime (x : Row) (t : Nat) := run x (t+1) (↑t+10)

theorem physical (x : Row) (t : Nat) : gate (frame x t)=atTime x t := by
  rw [gate,←Ruler.add,frame,atTime,show 9+↑(t+1:Nat)=(↑t:Int)+10 by omega]

theorem invariant (p : Target) (w : Word) (i : Nat) :
    State p (program p) (iterateSource next (initial p.prog w) i)
      (frame (input p w) (clock (radius p w) (input p w) i)) :=
  Span.invariant (correct (compiled p)) (init ..) (support p (program p) w) i

theorem advances (p : Target) (w : Word) (i : Nat)
    (g : ¬halted (iterateSource next (initial p.prog w) i)) :
    clock (radius p w) (input p w) i < clock (radius p w) (input p w) (i+1) :=
  Span.advance (correct (compiled p)) (init ..) (support p (program p) w) g

theorem signal (p : Target) (w : Word) (i : Nat) :
    atTime (input p w) (clock (radius p w) (input p w) i)=true ↔
      p.marked (iterateSource next (initial p.prog w) i) := by
  rw [←physical]
  exact output (invariant p w i)

theorem detects (p : Target) (w : Word) :
    Halts next p.marked (initial p.prog w) ↔
      ∃ i, atTime (input p w) (clock (radius p w) (input p w) i)=true :=
  exists_congr fun i => (signal p w i).symm

theorem stops (p : Target) (w : Word) :
    Halts next halted (initial p.prog w) ↔
      ∃ i, frame (input p w) (clock (radius p w) (input p w) i) 2=true := by
  apply exists_congr
  intro i
  obtain ⟨j,_,e⟩ := invariant p w i
  rw [e,empty]
  simp [halted]

def snapshot (B : Nat) (x : Row) : Target × Nat × Word :=
  let W := Span.width x B
  let j := Span.position W 32/6
  let n := Span.content W 32
  let p := decoder (endData n).2
  (p,(phase p j).val,read j n)

theorem readout {p : Target} {c : Config p.prog} {x : Row} {B : Nat}
    (h : State p (program p) c x) (g : Span.covers x B) :
    snapshot B x=(p,c.phase.val,c.tape) := by
  obtain ⟨j,a,rfl⟩ := h
  unfold snapshot
  dsimp only
  rw [address p _ j _ g,Nat.mul_div_cancel_left _ (by decide),content p _ j _ g,boundary,
      recovered,a]
  dsimp only
  rw [compiled]

end Rule30.Rotor.Front.Pair.Compass.Bell
